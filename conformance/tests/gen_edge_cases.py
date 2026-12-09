# Edge cases found in adversarial review of the model, in the regression format of
# conformance/src/difftest.rs (`Case`). Regenerate with
#   python3 conformance/tests/gen_edge_cases.py conformance/tests/regressions/edge
# (it empties the output directory first). `sbpf-difftest --regressions`
# runs every *.json under conformance/tests/regressions/, subdirectories included.
import json, struct, os, sys
OUT = sys.argv[1]
os.makedirs(OUT, exist_ok=True)
for f in os.listdir(OUT): os.remove(os.path.join(OUT, f))

def I(opc, dst=0, src=0, off=0, imm=0):
    return struct.pack('<BBhi', opc, (dst & 0xf) | (src << 4), off, imm)
def LDDW(dst, v):
    v &= (1<<64)-1
    lo = v & 0xffffffff; hi = v >> 32
    return struct.pack('<BBhI', 0x18, dst, 0, lo) + struct.pack('<BBhI', 0, 0, 0, hi)
def MOV(dst, v):
    if -2**31 <= (v if v < 2**63 else v - 2**64) < 2**31 and v < 2**31 or v >= 2**64 - 2**31:
        return I(0xb7, dst, 0, 0, v if v < 2**31 else v - 2**64)
    return LDDW(dst, v)
EXIT = I(0x95)
def CALLSYS(h): return I(0x85, 0, 0, 0, h - 2**32 if h >= 2**31 else h)
MEMCPY=0x717cc4a3; MEMMOVE=0x434371f8; MEMSET=0x3770fb22; MEMCMP=0x5fdcde31; REM=0xedef5aee; RET=0xa226d3eb

STACK=0x200000000; HEAP=0x300000000; INPUT=0x400000000
def regions(stack=8192, heap=64, inp=32, extra=()):
    r = [dict(vaddr=STACK, len=stack, writable=True, data=""),
         dict(vaddr=HEAP, len=heap, writable=True, data=bytes(range(heap % 256)).hex() if heap else ""),
         dict(vaddr=INPUT, len=inp, writable=True, data=bytes((7*i+3) & 0xff for i in range(inp)).hex())]
    r += list(extra)
    return r
def regs(**kw):
    r = [0]*11; r[10] = STACK + 4096
    for k, v in kw.items(): r[int(k[1:])] = v & ((1<<64)-1)
    return r
n = 0
def case(name, prog, cu=1000, rg=None, rgs=None, rodata=b"", entry=0):
    global n
    n += 1
    c = dict(name=name, note="review attack", text=b"".join(prog).hex(), rodata=rodata.hex(), entry=entry,
             cu=cu, regs=rgs or regs(), regions=rg or regions(), full_mem=True)
    json.dump(c, open(os.path.join(OUT, f"{n:03d}-{name}.json"), "w"))

# --- ALU32 sign extension
for (op, a, b) in [(0x04, 0x7fffffff, 1), (0x04, 0xffffffff, 1), (0x14, 0, 1), (0x14, 0x80000000, 1),
                   (0x24, 0x10000, 0x10000), (0x24, 0x7fffffff, 2), (0x24, 0xffffffff, 0xffffffff), (0x0c, 0x123456787fffffff, 1),
                   (0x1c, 0xffffffff00000000, 1), (0x2c, 0xdeadbeef00008000, 0x00010000)]:
    if op & 8:
        case(f"alu32-{op:02x}-{a:x}-{b:x}", [MOV(1, a), MOV(2, b), I(op, 1, 2), I(0xbf, 0, 1), EXIT])
    else:
        case(f"alu32-{op:02x}-{a:x}-{b:x}", [MOV(1, a), I(op, 1, 0, 0, b if b < 2**31 else b - 2**32), I(0xbf, 0, 1), EXIT])
# --- div/mod imm (64 and 32) by negative / boundary imm
for op in [0x37, 0x97, 0x34, 0x94]:
    for a in [0, 1, 0xffffffffffffffff, 0x8000000000000000, 0xfffffffe, 0x1_0000_0005, 0x7fffffffffffffff]:
        for imm in [-1, -2, 1, 2**31-1, -2**31, 3]:
            case(f"divmod-{op:02x}-{a:x}-{imm & 0xffffffff:x}", [MOV(1, a), I(op, 1, 0, 0, imm), I(0xbf, 0, 1), EXIT])
# div/mod reg by values zero in low half only
for op in [0x3f, 0x9f, 0x3c, 0x9c]:
    for b in [0, 0x1_0000_0000, 0xffffffff, 1]:
        case(f"divmodreg-{op:02x}-{b:x}", [MOV(1, 0x123456789abcdef0), MOV(2, b), I(op, 1, 2), I(0xbf, 0, 1), EXIT])
# --- shifts by register amounts
for op in [0x6f, 0x7f, 0xcf, 0x6c, 0x7c, 0xcc]:
    for amt in [0, 1, 31, 32, 33, 63, 64, 65, 0x1_0000_0001, 0xffffffffffffffff, 0x100000000 + 63]:
        case(f"shift-{op:02x}-{amt:x}", [MOV(1, 0x8000_0001_8000_0001), MOV(2, amt), I(op, 1, 2), I(0xbf, 0, 1), EXIT])
# shift imms (in-range only)
for op in [0x67, 0x77, 0xc7]:
    for amt in [0, 1, 31, 32, 63]:
        case(f"shimm-{op:02x}-{amt}", [MOV(1, 0x8000_0001_8000_0001), I(op, 1, 0, 0, amt), I(0xbf, 0, 1), EXIT])
for op in [0x64, 0x74, 0xc4]:
    for amt in [0, 1, 31]:
        case(f"shimm-{op:02x}-{amt}", [MOV(1, 0x8000_0001_8000_0001), I(op, 1, 0, 0, amt), I(0xbf, 0, 1), EXIT])
# --- le/be
for op in [0xd4, 0xdc]:
    for w in [16, 32, 64]:
        case(f"endian-{op:02x}-{w}", [MOV(1, 0x0102030405060708), I(op, 1, 0, 0, w), I(0xbf, 0, 1), EXIT])
        case(f"endian-{op:02x}-{w}-b", [MOV(1, 0xf1f2f3f4f5f6f7f8), I(op, 1, 0, 0, w), I(0xbf, 0, 1), EXIT])
# --- neg
for op in [0x84, 0x87]:
    for a in [0, 1, 0x80000000, 0x8000000000000000, 0xffffffff00000001, 0x1_0000_0000]:
        case(f"neg-{op:02x}-{a:x}", [MOV(1, a), I(op, 1), I(0xbf, 0, 1), EXIT])
# mov32 reg/imm
case("mov32reg", [MOV(1, 0xffffffff80000000), I(0xbc, 2, 1), I(0xbf, 0, 2), EXIT])
case("mov32imm", [I(0xb4, 2, 0, 0, -1), I(0xbf, 0, 2), EXIT])
case("mov64imm", [I(0xb7, 2, 0, 0, -1), I(0xbf, 0, 2), EXIT])
# --- JMP32 signed/unsigned, hi halves differ
jops = [0x16,0x1e,0x26,0x2e,0x36,0x3e,0xa6,0xae,0xb6,0xbe,0x46,0x4e,0x56,0x5e,0x66,0x6e,0x76,0x7e,0xc6,0xce,0xd6,0xde]
jops64 = [o - 1 for o in jops]
vals = [(0x1_0000_0000, 0), (0xffffffff_80000000, 0x7fffffff), (0x80000000, 0xffffffff_80000000), (5, 0xffffffff_00000005), (0xffffffff, 1), (0x7fffffff, 0x80000000)]
for op in jops + jops64:
    for (a, b) in vals:
        if op & 8:
            prog = [MOV(1, a), MOV(2, b), I(op, 1, 2, 2), MOV(0, 1), EXIT, MOV(0, 2), EXIT]
        else:
            bb = b & 0xffffffff
            prog = [MOV(1, a), I(op, 1, 0, 2, bb if bb < 2**31 else bb - 2**32), MOV(0, 1), EXIT, MOV(0, 2), EXIT]
        case(f"jmp-{op:02x}-{a:x}-{b:x}", prog)
# --- callx targets. Program: [lddw r1, target(2 slots)] [callx r1] [exit] [mov r0,7] [exit] [lddw r3,..(2)] [exit]
TEXT = 0x100000000
def callx_prog(target):
    body = [LDDW(1, target), I(0x8d, 1), EXIT, MOV(0, 7), EXIT, LDDW(3, 0x1122334455667788), EXIT]
    return body
nslots = 2+1+1+1+1+2+1
for name, t in [("ok", TEXT+8*4), ("mis1", TEXT+8*4+1), ("mis7", TEXT+8*4+7), ("lddw2nd", TEXT+8*7), ("last", TEXT+8*(nslots-1)),
                ("end", TEXT+8*nslots), ("end-1", TEXT+8*nslots-1), ("below", TEXT-8), ("below1", TEXT-1), ("zero", 0), ("max", 2**64-1),
                ("wrap", TEXT + 2**64 - 8*0 - 0 if False else (TEXT + (2**61)*8) % 2**64), ("self", TEXT+8*2), ("entry", TEXT)]:
    case(f"callx-{name}", callx_prog(t), cu=200)
# callx with r10 frames; callx misaligned with r reg dst != 1
# --- call imm internal: src=1 good, src=1 out of range, src=0 unknown hash, src=1 negative, src=1 to lddw 2nd
def callimm(src, imm): return I(0x85, 0, src, 0, imm)
case("call-src1-ok", [callimm(1, 1), EXIT, MOV(0, 9), EXIT])
case("call-src1-end", [callimm(1, 3), EXIT, MOV(0, 9), EXIT])
case("call-src1-lastslot", [callimm(1, 2), EXIT, MOV(0, 9), EXIT])
case("call-src1-neg", [EXIT, callimm(1, -2), EXIT], entry=1)
case("call-src1-negfar", [EXIT, callimm(1, -3), EXIT], entry=1)
case("call-src1-self", [callimm(1, -1), EXIT], cu=500)
case("call-src0-unknown", [callimm(0, 12345), EXIT])
case("call-src1-syshash", [callimm(1, REM - 2**32), EXIT])
case("call-src1-lddw2", [callimm(1, 2), EXIT, LDDW(2, 5), EXIT])
# --- call depth: recursion f: r6 += 1; if r6 == N exit; call f; exit
for N in [62, 63, 64, 65]:
    prog = [I(0x07, 6, 0, 0, 1), I(0x15, 6, 0, 2, N), callimm(1, -3), EXIT, I(0xbf, 0, 6), EXIT]
    case(f"depth-{N}", prog, cu=5000, rg=regions(stack=64*4096))
# callx depth: entry at mov r6..., recursion via callx
for N in [63, 64]:
    prog = [LDDW(1, TEXT + 8*2), I(0x07, 6, 0, 0, 1), I(0x15, 6, 0, 2, N), I(0x8d, 1), EXIT, I(0xbf, 0, 6), EXIT]
    case(f"depthx-{N}", prog, cu=5000, rg=regions(stack=64*4096))
# depth 63 with an invalid callx target (pushFrame before target check)
prog = [LDDW(1, TEXT + 8*2), I(0x07, 6, 0, 0, 1), I(0x15, 6, 0, 3, 63), I(0x8d, 1), EXIT, EXIT, MOV(1, 0), I(0x8d, 1), EXIT]
case("depth63-badcallx", prog, cu=5000, rg=regions(stack=64*4096))
# exit at depth 0 vs nested, callee clobbers r6-r9, r10
prog = [MOV(6, 6), MOV(7, 7), MOV(8, 8), MOV(9, 9), callimm(1, 2), I(0xbf, 0, 10), EXIT,
        MOV(6, 66), MOV(7, 77), MOV(8, 88), MOV(9, 99), MOV(1, 1), MOV(2, 2), MOV(0, 5), EXIT]
case("nested-exit-restore", prog)
# --- memory straddles
for base, ln, nm in [(STACK, 8192, "stack"), (HEAP, 64, "heap"), (INPUT, 32, "input")]:
    for w, ldop, stop in [(1, 0x71, 0x73), (2, 0x69, 0x6b), (4, 0x61, 0x63), (8, 0x79, 0x7b)]:
        for k in range(0, 10):
            addr = base + ln - k
            case(f"ld-{nm}-w{w}-end-{k}", [LDDW(1, addr), I(ldop, 0, 1, 0, 0), EXIT])
            case(f"st-{nm}-w{w}-end-{k}", [LDDW(1, addr), MOV(2, 0x0102030405060708), I(stop, 1, 2, 0, 0), EXIT])
        for k in range(1, 3):
            case(f"ld-{nm}-w{w}-start-{k}", [LDDW(1, base - k), I(ldop, 0, 1, 0, 0), EXIT])
# just below 0x2_0000_0000 and other boundaries
for a in [0x1ffffffff, 0x1fffffff8, 0x1fffffffc, 0x100000000, 0x0, 0xffffffffffffffff, 0xfffffffffffffff8, 0x2ffffffff, 0x3ffffffff, 0x4ffffffff, 0x500000000]:
    for w, ldop in [(1, 0x71), (8, 0x79)]:
        case(f"ld-addr-{a:x}-w{w}", [LDDW(1, a), I(ldop, 0, 1, 0, 0), EXIT])
# with rodata: load from rodata end and store to rodata
ro = bytes(range(16))
for k in range(0, 10):
    case(f"ro-ld-end-{k}", [MOV(1, 16 - k), I(0x79, 0, 1, 0, 0), EXIT], rodata=ro)
case("ro-st", [MOV(1, 0), I(0x7a, 1, 0, 0, 5), EXIT], rodata=ro)
# offset arithmetic: negative offsets crossing
case("off-neg", [LDDW(1, HEAP + 8), I(0x79, 0, 1, -8, 0), EXIT])
case("off-neg-cross", [LDDW(1, HEAP + 4), I(0x79, 0, 1, -8, 0), EXIT])
case("off-wrap", [LDDW(1, 0xffffffffffffffff), I(0x71, 0, 1, 1, 0), EXIT], rodata=ro)
# unaligned accesses
for k in range(1, 8):
    case(f"unaligned-{k}", [LDDW(1, HEAP + k), MOV(2, 0x1122334455667788), I(0x7b, 1, 2, 0, 0), I(0x79, 0, 1, 0, 0), EXIT])
# adjacent regions: input + readonly directly after, writable after gap at odd vaddr
adj = [dict(vaddr=INPUT + 32, len=16, writable=False, data="aa"*16), dict(vaddr=INPUT + 0x1003, len=9, writable=True, data="")]
for k in range(0, 9):
    case(f"adj-ld-{k}", [LDDW(1, INPUT + 32 - k), I(0x79, 0, 1, 0, 0), EXIT], rg=regions(extra=adj))
    case(f"adj-st-ro-{k}", [LDDW(1, INPUT + 32 + 16 - k), I(0x72, 1, 0, 0, 1), EXIT], rg=regions(extra=adj))
    case(f"odd-st-{k}", [LDDW(1, INPUT + 0x1003 + 9 - k), I(0x7a, 1, 0, 0, -1), EXIT], rg=regions(extra=adj))
# gap between input end and odd region
case("gap-ld", [LDDW(1, INPUT + 0x1000), I(0x71, 0, 1, 0, 0), EXIT], rg=regions(extra=adj))
# --- memcpy overlap
def mc(sc, d, s, n, extra=[]):
    return extra + [LDDW(1, d), LDDW(2, s), LDDW(3, n), CALLSYS(sc), EXIT]
for sc, nm in [(MEMCPY, "memcpy"), (MEMMOVE, "memmove")]:
    for d, s, nn in [(INPUT, INPUT + 8, 8), (INPUT, INPUT + 8, 9), (INPUT + 8, INPUT, 8), (INPUT + 8, INPUT, 9), (INPUT, INPUT, 0),
                    (INPUT, INPUT, 1), (INPUT+1, INPUT, 31), (INPUT, INPUT+1, 31), (INPUT, INPUT + 16, 16), (INPUT, INPUT+16, 17),
                    (HEAP, INPUT, 64), (HEAP, INPUT, 33), (HEAP, INPUT, 32), (INPUT, HEAP, 32), (0, 0, 0), (0xffffffffffffffff, 0, 0),
                    (HEAP, 2**64 - 4, 8), (2**64-4, HEAP, 8), (HEAP+60, INPUT, 4), (HEAP+60, INPUT, 5), (HEAP, 0x100000000, 8)]:
        case(f"{nm}-{d:x}-{s:x}-{nn}", mc(sc, d, s, nn))
# memset
for d, c, nn in [(HEAP, 0x1ff, 64), (HEAP, 0xab, 65), (HEAP + 1, -1, 63), (0x100000000, 1, 1), (HEAP, 0, 0), (INPUT+32, 1, 1)]:
    case(f"memset-{d:x}-{nn}", mc(MEMSET, d, c & (2**64-1), nn))
case("memset-ro", mc(MEMSET, 0, 1, 4), rodata=ro)
# memcmp: s1, s2, n, result ptr
def cmp(s1, s2, nn, rp, **kw):
    return [LDDW(1, s1), LDDW(2, s2), LDDW(3, nn), LDDW(4, rp), CALLSYS(MEMCMP), EXIT]
for rp in [HEAP, HEAP + 1, HEAP + 2, HEAP + 3, HEAP + 4, HEAP + 60, HEAP + 61, HEAP + 64, INPUT + 28, INPUT + 29, 0, INPUT + 0x1003, INPUT + 0x1004, INPUT + 0x1003 + 4, INPUT + 0x1003 + 5, INPUT + 0x1003 + 6, INPUT+32]:
    case(f"memcmp-rp-{rp:x}", cmp(INPUT, HEAP, 8, rp), rg=regions(extra=adj))
for s1, s2, nn in [(INPUT, INPUT, 32), (INPUT, HEAP, 0), (INPUT, HEAP, 1), (HEAP, INPUT, 1), (HEAP, INPUT, 33), (INPUT, HEAP, 32), (0x100000000, HEAP, 0), (0x100000000, HEAP, 1)]:
    case(f"memcmp-{s1:x}-{s2:x}-{nn}", cmp(s1, s2, nn, STACK))
# memcmp with result negative and with first diff deep
r = regions(heap=64)
r[1]["data"] = ("00"*20 + "ff" + "00"*43)
case("memcmp-neg", cmp(INPUT+0, HEAP, 32, STACK), rg=r)
r2 = regions(heap=64); r2[1]["data"] = (bytes((7*i+3) & 0xff for i in range(31)) + b"\x00" + b"\x00"*32).hex()
case("memcmp-diff-last", cmp(INPUT, HEAP, 32, STACK), rg=r2)
# result pointer overlapping inputs
case("memcmp-rp-overlap", cmp(INPUT, HEAP, 8, INPUT))
# --- CU exactly 0/1 left
case("cu0", [EXIT], cu=0)
case("cu1", [EXIT], cu=1)
case("cu2-two", [MOV(0, 1), EXIT], cu=2)
case("cu1-two", [MOV(0, 1), EXIT], cu=1)
# syscall exactly exhausting the meter: mov,mov,mov (3) + call(1) + memcpy cost 10 => exit needs 1
base = mc(MEMSET, HEAP, 0, 8)  # 3 lddw + call + exit = 5 insns; cost 10
for cu in [13, 14, 15, 16, 4, 5, 3]:
    case(f"memset-budget-{cu}", base, cu=cu)
for cu in [103, 104, 105, 106]:
    case(f"remaining-budget-{cu}", [MOV(9, 0), CALLSYS(REM), I(0xbf, 6, 0), CALLSYS(REM), EXIT], cu=cu)
for cu in [1000, 250, 205, 206, 207, 208, 209, 210, 211]:
    case(f"remaining-pair-{cu}", [CALLSYS(REM), I(0xbf, 6, 0), CALLSYS(REM), I(0xbf, 7, 0), EXIT], cu=cu)
# big n cost
for nn in [2499, 2500, 2749, 2750, 2**64-1, 250*1400000]:
    case(f"memcpy-cost-{nn:x}", mc(MEMCPY, HEAP, INPUT, nn), cu=20)
# set_return_data
for a, nn in [(INPUT, 0), (INPUT, 1), (INPUT, 32), (INPUT, 33), (0, 0), (INPUT, 1024), (INPUT, 1025), (STACK, 1024), (STACK, 1025), (2**64-1, 0)]:
    case(f"retdata-{a:x}-{nn}", [LDDW(1, a), LDDW(2, nn), CALLSYS(RET), EXIT])
case("retdata-twice-clear", [LDDW(1, INPUT), MOV(2, 8), CALLSYS(RET), LDDW(1, INPUT), MOV(2, 0), CALLSYS(RET), EXIT])
case("retdata-budget", [LDDW(1, STACK), MOV(2, 1000), CALLSYS(RET), EXIT], cu=104)
case("retdata-budget2", [LDDW(1, STACK), MOV(2, 1000), CALLSYS(RET), EXIT], cu=108)
# fall off the end
case("overrun", [MOV(0, 1)])
for N in [63, 64]:
    prog = [LDDW(1, TEXT + 8*2), I(0x07, 6, 0, 0, 1), I(0x15, 6, 0, 3, N), I(0x8d, 1), EXIT, EXIT, MOV(1, 0), I(0x8d, 1), EXIT]
    case(f"depth-badcallx-{N}", prog, cu=5000, rg=regions(stack=64*4096))
# stack store at frame top after deep calls: r10 at depth 63 = STACK + 64*4096; store below it
prog = [I(0x07, 6, 0, 0, 1), I(0x15, 6, 0, 2, 64), callimm(1, -3), EXIT, I(0x7a, 10, 0, -8, 7), I(0x79, 0, 10, -8, 0), I(0x7a, 10, 0, 0, 7), EXIT]
case("deep-stack-store", prog, cu=5000, rg=regions(stack=64*4096))
case("deep-stack-store-small", prog, cu=5000, rg=regions(stack=16*4096))
# memcmp sign of result: bytes 0x80 vs 0x7f; u8 compare not i8
r3 = regions(heap=64); r3[1]["data"] = "80"*64
r3[2]["data"] = "7f"*32
case("memcmp-u8", cmp(HEAP, INPUT, 4, STACK), rg=r3)
case("memcmp-u8-rev", cmp(INPUT, HEAP, 4, STACK), rg=r3)
# memmove reverse overlap preserves source
case("memmove-rev", mc(MEMMOVE, INPUT + 3, INPUT, 20))
case("memmove-fwd", mc(MEMMOVE, INPUT, INPUT + 3, 20))
print(n, "cases")
