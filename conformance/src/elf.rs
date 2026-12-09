//! Minimal sBPF v3 ELF writer and reader (semantics note §7.1).
//!
//! The writer emits exactly what `Executable::load_with_strict_parser`
//! (solana-sbpf-0.23.0/src/elf.rs:488-678) accepts: a 64-byte header with
//! `e_flags = 3`, one `PF_R` rodata header at vaddr 0 when there is rodata,
//! then the `PF_X` bytecode header at `0x1_0000_0000`, then the segments back
//! to back. No section headers.

pub const TEXT_VADDR: u64 = 0x1_0000_0000;

const EHDR: usize = 64;
const PHDR: usize = 56;
const PT_LOAD: u32 = 1;
const PF_X: u32 = 1;
const PF_R: u32 = 4;

/// An ELF holding `text` (and `rodata`, a multiple of 8 bytes, possibly
/// empty) with its entry point at slot `entry`.
pub fn build(text: &[u8], rodata: &[u8], entry: u64) -> Vec<u8> {
    assert!(text.len().is_multiple_of(8) && !text.is_empty());
    assert!(rodata.len().is_multiple_of(8));
    let phnum = if rodata.is_empty() { 1 } else { 2 };
    let data_start = EHDR + PHDR * phnum;
    let mut out = Vec::with_capacity(data_start + rodata.len() + text.len());
    // e_ident
    out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend_from_slice(&3u16.to_le_bytes()); // e_type = ET_DYN
    out.extend_from_slice(&247u16.to_le_bytes()); // e_machine = EM_BPF
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version
    out.extend_from_slice(&(TEXT_VADDR + 8 * entry).to_le_bytes()); // e_entry
    out.extend_from_slice(&(EHDR as u64).to_le_bytes()); // e_phoff
    out.extend_from_slice(&0u64.to_le_bytes()); // e_shoff
    out.extend_from_slice(&3u32.to_le_bytes()); // e_flags = SBPFv3
    out.extend_from_slice(&(EHDR as u16).to_le_bytes()); // e_ehsize
    out.extend_from_slice(&(PHDR as u16).to_le_bytes()); // e_phentsize
    out.extend_from_slice(&(phnum as u16).to_le_bytes()); // e_phnum
    out.extend_from_slice(&[0; 6]); // e_shentsize, e_shnum, e_shstrndx
    let mut phdr = |flags: u32, offset: usize, vaddr: u64, size: usize| {
        out.extend_from_slice(&PT_LOAD.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&(offset as u64).to_le_bytes());
        out.extend_from_slice(&vaddr.to_le_bytes());
        out.extend_from_slice(&vaddr.to_le_bytes());
        out.extend_from_slice(&(size as u64).to_le_bytes());
        out.extend_from_slice(&(size as u64).to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    };
    if !rodata.is_empty() {
        phdr(PF_R, data_start, 0, rodata.len());
    }
    phdr(PF_X, data_start + rodata.len(), TEXT_VADDR, text.len());
    out.extend_from_slice(rodata);
    out.extend_from_slice(text);
    out
}

/// What the strict loader takes from an ELF: text, rodata, text vaddr and
/// entry slot.
pub struct Parsed {
    pub text: Vec<u8>,
    pub rodata: Vec<u8>,
    /// The rodata's offset in the file (the VM borrows rodata from the ELF
    /// bytes, an `AlignedMemory<16>`, so this fixes its host alignment).
    pub rodata_offset: usize,
    pub vaddr: u64,
    pub entry: u64,
}

fn u16_at(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes(b[o..o + 2].try_into().unwrap())
}
fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().unwrap())
}
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}

/// Read the program headers the way the strict parser does (note §7.2: the
/// first header is rodata iff its flags are `PF_R`, then the `PF_X` one).
/// Only the fields needed here; the VM's own loader validates the rest.
pub fn parse(elf: &[u8]) -> Result<Parsed, String> {
    if elf.len() < EHDR || elf[..4] != [0x7f, b'E', b'L', b'F'] {
        return Err("not an ELF".into());
    }
    let phoff = u64_at(elf, 32) as usize;
    let phnum = u16_at(elf, 56) as usize;
    let entry_addr = u64_at(elf, 24);
    let ph = |k: usize| {
        let o = phoff + PHDR * k;
        (
            u32_at(elf, o + 4),
            u64_at(elf, o + 8) as usize,
            u64_at(elf, o + 16),
            u64_at(elf, o + 32) as usize,
        )
    };
    if phnum == 0 {
        return Err("no program headers".into());
    }
    let (rodata, rodata_offset, text_ph) = if ph(0).0 == PF_R {
        let (_, off, _, size) = ph(0);
        (elf[off..off + size].to_vec(), off, 1)
    } else {
        (Vec::new(), 0, 0)
    };
    let (flags, off, vaddr, size) = ph(text_ph);
    if flags != PF_X {
        return Err("no PF_X header".into());
    }
    Ok(Parsed {
        text: elf[off..off + size].to_vec(),
        rodata,
        rodata_offset,
        vaddr,
        entry: (entry_addr - vaddr) / 8,
    })
}
