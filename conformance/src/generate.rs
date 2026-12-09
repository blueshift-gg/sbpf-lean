//! Random sBPF v3 programs and states for the differential test.
//!
//! Every case is a function of `(seed, index)`. A case first picks a
//! generator kind; each kind targets a part of the semantics:
//!
//! - `random`: any mix of the 113 opcodes, jumps, calls and syscalls.
//! - `alu`: the instructions whose v3 behaviour differs from classic eBPF,
//!   with boundary operands: 32-bit `add`/`sub`/`mul` (sign-extending),
//!   `div`/`mod` by an immediate (unsigned by the sign-extended value), the
//!   other ALU32 ops (zero-extending), shifts by register counts beyond the
//!   width, `neg`, `le`/`be`, JMP32 conditions on values that differ only in
//!   the high half, and `callx` through `dst`.
//! - `mem`: loads and stores at region edges: straddling the end (and the
//!   start) of rodata, stack, heap and input regions, an input region with an
//!   adjacent read-only region, gaps between regions, the unmapped code
//!   segment, address wrap-around, and stores to read-only regions.
//! - `syscall`: the six modelled syscalls with edge arguments: lengths around
//!   multiples of 250 and huge ones (cost exhausting the meter), ranges
//!   straddling region ends, overlapping `sol_memcpy_`, misaligned and
//!   read-only `sol_memcmp_` result pointers, return data of 0, 1024 and 1025
//!   bytes, and `sol_remaining_compute_units` pairs (self-inclusion).
//! - `call`: internal calls and `callx` to valid, misaligned, out-of-range and
//!   `lddw`-second-slot targets, `call` with `src` outside {0, 1}, unknown
//!   syscall hashes, and recursion through the 64-frame limit.
//! - `cu`: short straight-line programs, whose budget sweep below then lands
//!   on every instruction.
//!
//! The CU budget is then either the Mollusk limit, a small random one, or
//! (in most cases) derived from a probe run in the VM: with `C` the CUs the
//! program consumes up to its exit or fault, the budget is one of `C` (the
//! last instruction runs with exactly 1 CU left), `C - 1`, `C + 1`, `C - 2`,
//! or a random value below `C`. Around a syscall, `C - k` for small `k`
//! makes the syscall's own charge exceed the meter.

use crate::{
    elf::TEXT_VADDR,
    vm::{self, Loaders, RegionSpec},
};
use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START};

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }
    /// splitmix64
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            self.next() % n
        }
    }
    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }
    pub fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize]
    }
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

pub const SYS_MEMCPY: u32 = 0x717c_c4a3;
pub const SYS_MEMMOVE: u32 = 0x4343_71f8;
pub const SYS_MEMSET: u32 = 0x3770_fb22;
pub const SYS_MEMCMP: u32 = 0x5fdc_de31;
pub const SYS_REMAINING: u32 = 0xedef_5aee;
pub const SYS_RETURN_DATA: u32 = 0xa226_d3eb;

/// One raw instruction slot.
#[derive(Clone, Copy, Debug)]
pub struct I {
    pub opc: u8,
    pub dst: u8,
    pub src: u8,
    pub off: i16,
    pub imm: i32,
}

pub fn ins(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> I {
    I {
        opc,
        dst,
        src,
        off,
        imm,
    }
}

impl I {
    fn bytes(self) -> [u8; 8] {
        let mut b = [0u8; 8];
        b[0] = self.opc;
        b[1] = (self.dst & 0xf) | (self.src << 4);
        b[2..4].copy_from_slice(&self.off.to_le_bytes());
        b[4..8].copy_from_slice(&self.imm.to_le_bytes());
        b
    }
}

/// Where a jump or call goes, resolved after the body is complete.
#[derive(Clone, Copy, Debug)]
pub enum Target {
    /// Item index.
    Label(usize),
    /// Any item, chosen at the end (`back` allows backward targets).
    Any { back: bool },
}

#[derive(Clone, Debug)]
pub enum Item {
    I(I),
    Lddw(u8, u64),
    /// `lddw dst, TEXT_VADDR + 8 * (slot(target) + delta) + junk`.
    LddwText {
        dst: u8,
        target: Target,
        delta: i64,
        junk: u64,
    },
    /// A jump; `off` is patched to reach the target.
    Jmp {
        i: I,
        target: Target,
    },
    /// `call` with this `src`, `imm` patched to `slot(target) + delta - (pc + 1)`.
    Call {
        src: u8,
        target: Target,
        delta: i64,
    },
}

#[derive(Default)]
pub struct Asm {
    pub items: Vec<Item>,
}

impl Asm {
    pub fn i(&mut self, i: I) -> usize {
        self.items.push(Item::I(i));
        self.items.len() - 1
    }
    pub fn lddw(&mut self, dst: u8, v: u64) {
        self.items.push(Item::Lddw(dst, v));
    }
    /// `dst = v` in the cheapest form (`mov64 imm` when it sign-extends right).
    pub fn set(&mut self, dst: u8, v: u64) {
        if v as i64 >= i32::MIN as i64 && v as i64 <= i32::MAX as i64 {
            self.i(ins(0xb7, dst, 0, 0, v as i32));
        } else {
            self.lddw(dst, v);
        }
    }
    pub fn syscall(&mut self, hash: u32) {
        self.i(ins(0x85, 0, 0, 0, hash as i32));
    }
    pub fn exit(&mut self) -> usize {
        self.i(ins(0x95, 0, 0, 0, 0))
    }
    pub fn here(&self) -> usize {
        self.items.len()
    }

    /// Resolve `Any` targets and lay out the slots.
    pub fn assemble(&self, rng: &mut Rng) -> Vec<u8> {
        let n = self.items.len();
        let mut slot = Vec::with_capacity(n + 1);
        let mut s = 0usize;
        for it in &self.items {
            slot.push(s);
            s += match it {
                Item::Lddw(..) | Item::LddwText { .. } => 2,
                _ => 1,
            };
        }
        slot.push(s);
        let mut out = Vec::with_capacity(8 * s);
        for (k, it) in self.items.iter().enumerate() {
            let mut resolve = |t: Target| match t {
                Target::Label(l) => l,
                Target::Any { back } => {
                    if back || k + 1 >= n {
                        rng.below(n as u64) as usize
                    } else {
                        k + 1 + rng.below((n - k - 1) as u64) as usize
                    }
                }
            };
            let pc = slot[k] as i64;
            match *it {
                Item::I(i) => out.extend_from_slice(&i.bytes()),
                Item::Lddw(d, v) => {
                    out.extend_from_slice(&ins(0x18, d, 0, 0, v as u32 as i32).bytes());
                    out.extend_from_slice(&ins(0, 0, 0, 0, (v >> 32) as u32 as i32).bytes());
                }
                Item::LddwText {
                    dst,
                    target,
                    delta,
                    junk,
                } => {
                    let l = resolve(target);
                    let v = TEXT_VADDR
                        .wrapping_add((8 * (slot[l] as i64 + delta)) as u64)
                        .wrapping_add(junk);
                    out.extend_from_slice(&ins(0x18, dst, 0, 0, v as u32 as i32).bytes());
                    out.extend_from_slice(&ins(0, 0, 0, 0, (v >> 32) as u32 as i32).bytes());
                }
                Item::Jmp { i, target } => {
                    // Jump targets must be instruction starts inside the program.
                    let l = resolve(target).min(n - 1);
                    let off = slot[l] as i64 - (pc + 1);
                    out.extend_from_slice(
                        &I {
                            off: off as i16,
                            ..i
                        }
                        .bytes(),
                    );
                }
                Item::Call { src, target, delta } => {
                    let l = resolve(target);
                    let imm = slot[l] as i64 + delta - (pc + 1);
                    out.extend_from_slice(&ins(0x85, 0, src, 0, imm as i32).bytes());
                }
            }
        }
        out
    }
}

/// The memory layout of a case: rodata (in the ELF) and the other regions.
pub struct Layout {
    pub rodata: Vec<u8>,
    pub regions: Vec<RegionSpec>,
}

impl Layout {
    /// `(start, len, writable)` of every region, rodata first.
    pub fn spans(&self) -> Vec<(u64, u64, bool)> {
        std::iter::once((0, self.rodata.len() as u64, false))
            .chain(self.regions.iter().map(|r| (r.vaddr, r.len, r.writable)))
            .collect()
    }
}

pub const STACK_TOP_FRAME: u64 = MM_STACK_START + 4096;

pub fn layout(rng: &mut Rng) -> Layout {
    let rodata = if rng.chance(1, 3) {
        let n = 8 * (1 + rng.below(8)) as usize;
        rng.bytes(n)
    } else {
        Vec::new()
    };
    let stack_len = if rng.chance(1, 16) {
        64 * 4096
    } else {
        rng.pick(&[4096u64, 8192, 12288, 16384])
    };
    let mut regions = vec![RegionSpec {
        vaddr: MM_STACK_START,
        len: stack_len,
        writable: true,
        data: if rng.chance(1, 2) {
            Vec::new()
        } else {
            rng.bytes((4096 + 64).min(stack_len as usize))
        },
    }];
    let heap_len = if rng.chance(1, 32) {
        32768
    } else {
        rng.pick(&[0u64, 8, 13, 64, 256])
    };
    regions.push(RegionSpec {
        vaddr: MM_HEAP_START,
        len: heap_len,
        writable: true,
        data: rng.bytes(heap_len.min(256) as usize),
    });
    let input_len = 16 + rng.below(497);
    let mut input = rng.bytes(input_len as usize);
    input[..8].copy_from_slice(&0u64.to_le_bytes());
    regions.push(RegionSpec {
        vaddr: MM_INPUT_START,
        len: input_len,
        writable: true,
        data: input,
    });
    if rng.chance(1, 3) {
        // An adjacent read-only region, like a read-only account after a
        // writable one.
        let n = 8 + rng.below(57);
        regions.push(RegionSpec {
            vaddr: MM_INPUT_START + input_len,
            len: n,
            writable: false,
            data: rng.bytes(n as usize),
        });
    }
    if rng.chance(1, 3) {
        // A region after a gap, at any alignment (the host buffer is
        // 16-aligned, so `sol_memcmp_`'s result alignment is relative to the
        // region start).
        let n = 8 + rng.below(120);
        regions.push(RegionSpec {
            vaddr: MM_INPUT_START + 0x1000 + rng.below(16),
            len: n,
            writable: rng.chance(1, 2),
            data: rng.bytes(n as usize),
        });
    }
    Layout { rodata, regions }
}

/// Boundary 64-bit values.
const EDGE64: &[u64] = &[
    0,
    1,
    2,
    0x7f,
    0x80,
    0xff,
    0x100,
    0x7fff,
    0x8000,
    0xffff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x1_7fff_ffff,
    0x1_8000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0x8000_0000_0000_0001,
    0xffff_ffff_7fff_ffff,
    0xffff_ffff_8000_0000,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
    31,
    32,
    33,
    63,
    64,
    65,
];

/// Boundary 32-bit immediates.
const EDGE32: &[i32] = &[
    0,
    1,
    -1,
    2,
    -2,
    7,
    16,
    31,
    32,
    63,
    64,
    255,
    0x7fff,
    -0x8000,
    0xffff,
    i32::MAX,
    i32::MIN,
    i32::MIN + 1,
];

pub fn val64(rng: &mut Rng) -> u64 {
    match rng.below(4) {
        0 => rng.next(),
        1 => rng.next() >> rng.below(64),
        _ => rng.pick(EDGE64),
    }
}

pub fn imm32(rng: &mut Rng) -> i32 {
    if rng.chance(1, 3) {
        rng.next() as i32
    } else {
        rng.pick(EDGE32)
    }
}

/// An address near an edge of one of the layout's regions (or of the
/// address space), for an access of `w` bytes.
pub fn edge_addr(rng: &mut Rng, lay: &Layout, w: u64) -> u64 {
    let spans = lay.spans();
    let (start, len, _) = spans[rng.below(spans.len() as u64) as usize];
    let end = start + len;
    match rng.below(10) {
        // straddling or touching the end
        0..=3 => end.wrapping_sub(rng.below(w + 2)),
        // straddling or touching the start
        4..=5 => start.wrapping_sub(rng.below(w + 1)),
        // inside
        6 => start + rng.below(len.max(1)),
        7 => rng.pick(&[
            0,
            8,
            TEXT_VADDR,
            TEXT_VADDR + 8,
            MM_STACK_START - 8,
            MM_HEAP_START - 1,
            MM_INPUT_START - 4,
            0xffff_ffff_ffff_fff8,
            0xffff_ffff_ffff_ffff,
        ]),
        8 => STACK_TOP_FRAME - 8 * rng.below(16),
        _ => end + rng.below(16),
    }
}

/// A pointer for a memory instruction or syscall: mostly in-bounds, often
/// at an edge.
pub fn ptr(rng: &mut Rng, lay: &Layout, w: u64) -> u64 {
    if rng.chance(1, 2) {
        edge_addr(rng, lay, w)
    } else {
        let spans: Vec<_> = lay.spans().into_iter().filter(|s| s.1 > 0).collect();
        let (start, len, _) = spans[rng.below(spans.len() as u64) as usize];
        start + rng.below(len.saturating_sub(w).max(1))
    }
}

const ALU64_OPS: &[u8] = &[
    0x07, 0x0f, 0x17, 0x1f, 0x27, 0x2f, 0x37, 0x3f, 0x47, 0x4f, 0x57, 0x5f, 0x67, 0x6f, 0x77, 0x7f,
    0x87, 0x97, 0x9f, 0xa7, 0xaf, 0xb7, 0xbf, 0xc7, 0xcf,
];
const ALU32_OPS: &[u8] = &[
    0x04, 0x0c, 0x14, 0x1c, 0x24, 0x2c, 0x34, 0x3c, 0x44, 0x4c, 0x54, 0x5c, 0x64, 0x6c, 0x74, 0x7c,
    0x84, 0x94, 0x9c, 0xa4, 0xac, 0xb4, 0xbc, 0xc4, 0xcc, 0xd4, 0xdc,
];
const JMP_OPS: &[u8] = &[
    0x05, 0x15, 0x1d, 0x25, 0x2d, 0x35, 0x3d, 0x45, 0x4d, 0x55, 0x5d, 0x65, 0x6d, 0x75, 0x7d, 0xa5,
    0xad, 0xb5, 0xbd, 0xc5, 0xcd, 0xd5, 0xdd,
];
const JMP32_OPS: &[u8] = &[
    0x16, 0x1e, 0x26, 0x2e, 0x36, 0x3e, 0x46, 0x4e, 0x56, 0x5e, 0x66, 0x6e, 0x76, 0x7e, 0xa6, 0xae,
    0xb6, 0xbe, 0xc6, 0xce, 0xd6, 0xde,
];
const LDX_OPS: &[u8] = &[0x61, 0x69, 0x71, 0x79];
const ST_OPS: &[u8] = &[0x62, 0x6a, 0x72, 0x7a];
const STX_OPS: &[u8] = &[0x63, 0x6b, 0x73, 0x7b];

fn width(opc: u8) -> u64 {
    match opc & 0x18 {
        0x00 => 4,
        0x08 => 2,
        0x10 => 1,
        _ => 8,
    }
}

/// An immediate the verifier accepts for ALU opcode `opc`.
fn alu_imm(rng: &mut Rng, opc: u8) -> i32 {
    match opc {
        0x34 | 0x94 | 0x37 | 0x97 => loop {
            let v = imm32(rng);
            if v != 0 {
                break v;
            }
        },
        0x64 | 0x74 | 0xc4 => rng.below(32) as i32,
        0x67 | 0x77 | 0xc7 => rng.below(64) as i32,
        0xd4 | 0xdc => rng.pick(&[16, 32, 64]),
        _ => imm32(rng),
    }
}

/// A destination register (never r10).
fn dreg(rng: &mut Rng) -> u8 {
    if rng.chance(3, 4) {
        rng.below(6) as u8
    } else {
        rng.below(10) as u8
    }
}

fn sreg(rng: &mut Rng) -> u8 {
    rng.below(11) as u8
}

fn alu(rng: &mut Rng, a: &mut Asm, ops: &[u8]) {
    let opc = rng.pick(ops);
    let imm = alu_imm(rng, opc);
    a.i(ins(opc, dreg(rng), sreg(rng), 0, imm));
}

fn mem_op(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    let kind = rng.below(3);
    let opc = match kind {
        0 => rng.pick(LDX_OPS),
        1 => rng.pick(ST_OPS),
        _ => rng.pick(STX_OPS),
    };
    let w = width(opc);
    // The base: r10, or r5 freshly loaded with an edge address.
    let (base, off) = if rng.chance(1, 3) {
        (10u8, -(rng.below(4096 * 2) as i16) + rng.below(16) as i16)
    } else {
        let addr = ptr(rng, lay, w);
        let off = if rng.chance(1, 2) {
            0
        } else {
            rng.below(64) as i16 - 32
        };
        a.lddw(5, addr.wrapping_sub(off as i64 as u64));
        (5, off)
    };
    match kind {
        0 => a.i(ins(opc, dreg(rng), base, off, 0)),
        1 => a.i(ins(opc, base, 0, off, imm32(rng))),
        _ => a.i(ins(opc, base, sreg(rng), off, 0)),
    };
}

fn mem_len(rng: &mut Rng) -> u64 {
    match rng.below(8) {
        0 => 0,
        1 => rng.pick(&[1, 2, 7, 8, 9, 16]),
        2 => rng.pick(&[249, 250, 251, 499, 500, 501, 2500, 2749, 2750]),
        3 => rng.pick(&[
            u64::MAX,
            u64::MAX / 2,
            1 << 40,
            250 * 1_400_000,
            250 * 100_000 + 249,
        ]),
        _ => rng.below(64),
    }
}

fn syscall_op(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    match rng.below(7) {
        0 | 1 => {
            let n = mem_len(rng);
            let dst = ptr(rng, lay, n.min(64));
            let src = if rng.chance(1, 4) {
                dst.wrapping_add(rng.below(2 * n.min(16) + 1))
                    .wrapping_sub(n.min(16))
            } else {
                ptr(rng, lay, n.min(64))
            };
            a.lddw(1, dst);
            a.lddw(2, src);
            a.set(3, n);
            a.syscall(if rng.chance(1, 2) {
                SYS_MEMCPY
            } else {
                SYS_MEMMOVE
            });
        }
        2 => {
            let n = mem_len(rng);
            a.lddw(1, ptr(rng, lay, n.min(64)));
            a.set(2, val64(rng));
            a.set(3, n);
            a.syscall(SYS_MEMSET);
        }
        3 => {
            let n = mem_len(rng);
            let s1 = ptr(rng, lay, n.min(64));
            let s2 = if rng.chance(1, 4) {
                s1
            } else {
                ptr(rng, lay, n.min(64))
            };
            let res = match rng.below(3) {
                0 => STACK_TOP_FRAME - 4 * (1 + rng.below(8)),
                // anywhere in a writable region: the alignment rule is
                // relative to the region's start
                1 => {
                    let mut w: Vec<_> = lay
                        .spans()
                        .into_iter()
                        .filter(|s| s.2 && s.1 >= 4)
                        .collect();
                    let odd: Vec<_> = w.iter().copied().filter(|s| s.0 % 4 != 0).collect();
                    if !odd.is_empty() && rng.chance(2, 3) {
                        w = odd;
                    }
                    let (start, len, _) = w[rng.below(w.len() as u64) as usize];
                    start + rng.below(len - 3)
                }
                _ => ptr(rng, lay, 4),
            };
            a.lddw(1, s1);
            a.lddw(2, s2);
            a.set(3, n);
            a.lddw(4, res);
            a.syscall(SYS_MEMCMP);
        }
        4 | 5 => {
            a.syscall(SYS_REMAINING);
            if rng.chance(1, 2) {
                a.i(ins(0xbf, 6 + rng.below(4) as u8, 0, 0, 0));
            }
        }
        _ => {
            let n = match rng.below(4) {
                0 => rng.pick(&[0, 1, 8, 1023, 1024, 1025]),
                1 => mem_len(rng),
                _ => rng.below(40),
            };
            a.lddw(1, ptr(rng, lay, n.min(64)));
            a.set(2, n);
            a.syscall(SYS_RETURN_DATA);
        }
    }
}

/// A random call: internal, `callx`, or a bad one.
fn call_op(rng: &mut Rng, a: &mut Asm, loaders: &Loaders) {
    match rng.below(10) {
        0..=3 => {
            a.items.push(Item::Call {
                src: 1,
                target: Target::Any { back: true },
                delta: 0,
            });
        }
        4..=5 => {
            let r = rng.below(10) as u8;
            let junk = if rng.chance(1, 4) { rng.below(8) } else { 0 };
            a.items.push(Item::LddwText {
                dst: r,
                target: Target::Any { back: true },
                delta: 0,
                junk,
            });
            a.i(ins(0x8d, r, 0, 0, 0));
        }
        6 => {
            // callx to an arbitrary value
            let r = rng.below(10) as u8;
            let any = rng.next();
            a.lddw(
                r,
                rng.pick(&[
                    0,
                    TEXT_VADDR - 8,
                    TEXT_VADDR + 8 * 100_000,
                    STACK_TOP_FRAME,
                    u64::MAX,
                    any,
                ]),
            );
            a.i(ins(0x8d, r, 0, 0, 0));
        }
        7 => {
            // call with src outside {0, 1}
            a.items.push(Item::Call {
                src: 2 + rng.below(9) as u8,
                target: Target::Any { back: true },
                delta: 0,
            });
        }
        8 => {
            // unknown syscall hash (not registered by the real loader)
            let h = loop {
                let h = rng.next() as u32;
                if !vm::is_registered(loaders, h) {
                    break h;
                }
            };
            a.syscall(h);
        }
        _ => {
            // internal call to an arbitrary immediate
            let imm = rng.pick(&[-1i32, -2, 0, 1, 1000, i32::MIN, i32::MAX]);
            a.i(ins(0x85, 0, 1, 0, imm));
        }
    }
}

fn jump(rng: &mut Rng, a: &mut Asm) {
    let opc = if rng.chance(1, 2) {
        rng.pick(JMP_OPS)
    } else {
        rng.pick(JMP32_OPS)
    };
    let back = rng.chance(1, 5);
    a.items.push(Item::Jmp {
        i: ins(opc, rng.below(10) as u8, sreg(rng), 0, imm32(rng)),
        target: Target::Any { back },
    });
}

/// The general generator.
fn random_body(rng: &mut Rng, a: &mut Asm, lay: &Layout, loaders: &Loaders, n: usize) {
    for _ in 0..n {
        match rng.below(20) {
            0..=4 => alu(rng, a, ALU64_OPS),
            5..=7 => alu(rng, a, ALU32_OPS),
            8 => {
                let d = dreg(rng);
                a.lddw(d, val64(rng));
            }
            9..=11 => mem_op(rng, a, lay),
            12..=13 => jump(rng, a),
            14 => call_op(rng, a, loaders),
            15 => syscall_op(rng, a, lay),
            16 => {
                a.exit();
            }
            _ => alu(rng, a, ALU64_OPS),
        }
    }
}

/// Load `v` into `r`, apply `opc` (with `src` loaded with `w` for the
/// register forms), the `alu` generator's unit.
fn alu_case(rng: &mut Rng, a: &mut Asm) {
    let d = rng.below(6) as u8;
    let s = 6 + rng.below(4) as u8;
    a.lddw(d, val64(rng));
    a.lddw(s, val64(rng));
    match rng.below(9) {
        0 => {
            // sign-extending ALU32
            let opc = rng.pick(&[0x04u8, 0x0c, 0x14, 0x1c, 0x24, 0x2c]);
            a.i(ins(opc, d, s, 0, imm32(rng)));
        }
        1 => {
            // div/mod by an immediate: unsigned by the sign-extended (64) or
            // truncated (32) value
            let opc = rng.pick(&[0x34u8, 0x94, 0x37, 0x97]);
            a.i(ins(opc, d, 0, 0, alu_imm(rng, opc)));
        }
        2 => {
            // div/mod by a register, possibly zero (in either half)
            if rng.chance(1, 3) {
                a.lddw(
                    s,
                    rng.pick(&[0u64, 0x1_0000_0000, 0xffff_ffff_0000_0000, 1]),
                );
            }
            let opc = rng.pick(&[0x3cu8, 0x9c, 0x3f, 0x9f]);
            a.i(ins(opc, d, s, 0, 0));
        }
        3 => {
            // shifts by register counts: masked to the width
            let opc = rng.pick(&[0x6cu8, 0x7c, 0xcc, 0x6f, 0x7f, 0xcf]);
            a.set(
                s,
                rng.pick(&[0u64, 1, 31, 32, 33, 63, 64, 65, 0xffff_ffff, 0x1_0000_0001]),
            );
            a.i(ins(opc, d, s, 0, 0));
        }
        4 => {
            // the rest of ALU32 (zero-extending), neg, le/be
            alu(rng, a, ALU32_OPS);
        }
        5 => alu(rng, a, ALU64_OPS),
        6 => {
            // JMP32 / JMP64 conditions; the skipped `mov` records the outcome
            let opc = if rng.chance(2, 3) {
                rng.pick(JMP32_OPS)
            } else {
                rng.pick(JMP_OPS)
            };
            let next = a.here() + 2;
            a.items.push(Item::Jmp {
                i: ins(opc, d, s, 0, imm32(rng)),
                target: Target::Label(next),
            });
            a.i(ins(0xb7, 0, 0, 0, a.here() as i32));
        }
        7 => {
            // mov32 reg zero-extends, mov64 imm sign-extends
            let opc = rng.pick(&[0xbcu8, 0xb4, 0xb7]);
            a.i(ins(opc, d, s, 0, imm32(rng)));
        }
        _ => {
            // callx through dst to the next instruction after a tiny function
            let r = rng.below(10) as u8;
            let f = a.here() + 3;
            a.items.push(Item::LddwText {
                dst: r,
                target: Target::Label(f),
                delta: 0,
                junk: rng.pick(&[0, 0, 0, 1, 7]),
            });
            a.i(ins(0x8d, r, 0, 0, 0));
            let over = a.here() + 3;
            a.items.push(Item::Jmp {
                i: ins(0x05, 0, 0, 0, 0),
                target: Target::Label(over),
            });
            // f:
            a.i(ins(0x07, 0, 0, 0, 1));
            a.exit();
        }
    }
}

fn calls_body(rng: &mut Rng, a: &mut Asm, loaders: &Loaders) {
    match rng.below(5) {
        0 => {
            // Recursion `r1` deep: `f: if r1 == 0 goto ret; r1 -= 1; call f; ret: exit`
            // through `call` or `callx`; 63 nested frames are the limit.
            a.set(1, rng.pick(&[0u64, 1, 61, 62, 63, 64, 65, 100]));
            let via_callx = rng.chance(1, 2);
            if via_callx {
                a.items.push(Item::LddwText {
                    dst: 9,
                    target: Target::Label(a.here() + 2),
                    delta: 0,
                    junk: 0,
                });
            }
            // Half the time the base case is a `callx` to a bad target, so it
            // runs at depth r1: at 63 the frame push faults first
            // (callDepth), below it the target check does (invalidCall).
            let bad_end = rng.chance(1, 2);
            let f = a.here();
            let base = if bad_end { f + 5 } else { f + 3 };
            a.items.push(Item::Jmp {
                i: ins(0x15, 1, 0, 0, 0),
                target: Target::Label(base),
            });
            a.i(ins(0x07, 1, 0, 0, -1));
            if via_callx {
                a.i(ins(0x8d, 9, 0, 0, 0));
            } else {
                a.items.push(Item::Call {
                    src: 1,
                    target: Target::Label(f),
                    delta: 0,
                });
            }
            // ret: touch the frame, then return
            a.i(ins(0x7b, 10, 1, -8, 0));
            a.exit();
            if bad_end {
                let bad = rng.pick(&[0, TEXT_VADDR - 8, TEXT_VADDR + 8 * 100_000, u64::MAX]);
                a.lddw(8, bad);
                a.i(ins(0x8d, 8, 0, 0, 0));
                a.exit();
            }
        }
        1 => {
            // call to the second slot of an lddw, or just past the end
            let l = a.here();
            a.lddw(3, rng.next());
            a.exit();
            if rng.chance(1, 2) {
                a.items.push(Item::Call {
                    src: 1,
                    target: Target::Label(l),
                    delta: 1,
                });
            } else {
                a.items.push(Item::LddwText {
                    dst: 4,
                    target: Target::Label(l),
                    delta: 1,
                    junk: rng.below(8),
                });
                a.i(ins(0x8d, 4, 0, 0, 0));
            }
            a.exit();
        }
        2 => {
            // call to the end of the text (one past the last slot) or the last slot
            let src = 1;
            let end = Target::Any { back: true };
            a.items.push(Item::Call {
                src,
                target: end,
                delta: rng.pick(&[0, 1, -1]),
            });
            a.exit();
        }
        _ => {
            // a caller that keeps values in r6..r9 across a callee that clobbers them
            for r in 0..10u8 {
                a.set(r, val64(rng));
            }
            let callee = a.here() + 3;
            a.items.push(Item::Call {
                src: 1,
                target: Target::Label(callee),
                delta: 0,
            });
            if rng.chance(1, 2) {
                call_op(rng, a, loaders);
            }
            a.exit();
            // callee:
            for r in 0..10u8 {
                if rng.chance(1, 2) {
                    a.set(r, val64(rng));
                }
            }
            a.i(ins(0x7b, 10, 6, -8, 0));
            a.exit();
        }
    }
}

/// Initial registers: the ABI's `r1`/`r2`/`r10`, region pointers in
/// `r6..r9`, boundary values elsewhere.
fn regs(rng: &mut Rng, lay: &Layout) -> [u64; 11] {
    let mut r = [0u64; 11];
    for (k, v) in r.iter_mut().enumerate().take(10) {
        *v = if k >= 6 { ptr(rng, lay, 8) } else { val64(rng) };
    }
    if rng.chance(3, 4) {
        r[1] = MM_INPUT_START;
        r[2] = MM_INPUT_START + 16;
    }
    r[10] = STACK_TOP_FRAME;
    r
}

pub struct Gen {
    pub kind: &'static str,
    pub text: Vec<u8>,
    pub layout: Layout,
    pub regs: [u64; 11],
    pub entry: u64,
}

/// The program and state of case `(seed, index)`, before the budget.
pub fn program(seed: u64, index: u64, loaders: &Loaders) -> Gen {
    let mut rng = Rng::new(seed ^ index.wrapping_mul(0xd6e8_feb8_6659_fd93));
    rng.next();
    let lay = layout(&mut rng);
    let mut a = Asm::default();
    let kind = match rng.below(20) {
        0..=5 => "random",
        6..=8 => "alu",
        9..=11 => "mem",
        12..=14 => "syscall",
        15..=17 => "call",
        _ => "cu",
    };
    match kind {
        "random" => {
            let n = 4 + rng.below(40) as usize;
            random_body(&mut rng, &mut a, &lay, loaders, n);
        }
        "alu" => {
            for _ in 0..1 + rng.below(12) {
                alu_case(&mut rng, &mut a);
            }
        }
        "mem" => {
            for _ in 0..1 + rng.below(4) {
                mem_op(&mut rng, &mut a, &lay);
                if rng.chance(1, 3) {
                    alu(&mut rng, &mut a, ALU64_OPS);
                }
            }
        }
        "syscall" => {
            for _ in 0..1 + rng.below(4) {
                syscall_op(&mut rng, &mut a, &lay);
                if rng.chance(1, 4) {
                    alu(&mut rng, &mut a, ALU64_OPS);
                }
            }
        }
        "call" => calls_body(&mut rng, &mut a, loaders),
        _ => {
            for _ in 0..rng.below(6) {
                if rng.chance(1, 4) {
                    syscall_op(&mut rng, &mut a, &lay);
                } else {
                    alu(&mut rng, &mut a, ALU64_OPS);
                }
            }
        }
    }
    // Usually end with `exit`; otherwise run off the end.
    if a.items.is_empty() || rng.chance(15, 16) {
        a.exit();
    }
    // Extra functions for random call targets.
    if kind == "random" && rng.chance(1, 2) {
        for _ in 0..1 + rng.below(3) {
            for _ in 0..rng.below(4) {
                alu(&mut rng, &mut a, ALU64_OPS);
            }
            a.exit();
        }
    }
    let text = a.assemble(&mut rng);
    let regs = regs(&mut rng, &lay);
    Gen {
        kind,
        text,
        layout: lay,
        regs,
        entry: 0,
    }
}

/// The budget choice for a case, given the probe's consumption `c`
/// (`None` when there was no probe).
pub fn budget(seed: u64, index: u64, c: Option<u64>) -> u64 {
    let mut rng = Rng::new(seed ^ index.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xb0d9e7);
    let Some(c) = c else {
        return if rng.chance(1, 2) {
            1_400_000
        } else {
            rng.below(64)
        };
    };
    match rng.below(6) {
        0 => c,
        1 => c.saturating_sub(1),
        2 => c + 1,
        3 => c.saturating_sub(2),
        4 => rng.below(c + 1),
        _ => c.saturating_sub(1 + rng.below(4)),
    }
}

/// Should case `index` use a probe-derived budget?
pub fn probes(seed: u64, index: u64) -> bool {
    Rng::new(seed ^ index ^ 0x5eed).below(10) < 7
}
