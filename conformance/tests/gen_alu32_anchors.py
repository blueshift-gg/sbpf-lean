# Named anchors for the sign/zero extension of every ALU32 result, in the
# regression format of conformance/src/difftest.rs (`Case`). Regenerate with
#   python3 conformance/tests/gen_alu32_anchors.py conformance/tests/regressions/alu32
# (it empties the output directory first).
#
# In solana-sbpf 0.23.0 under SBPFVersion::V3 (no explicit sign extension of
# results), `add32`, `sub32` and `mul32` sign-extend their 32-bit result and
# the other ten ALU32 ops zero-extend it (interpreter.rs `sign_extension`;
# Sbpf/Semantics.lean `alu32`). One file per op, named
# `alu32-<op>-<sext|zext>.json`: the op on 32-bit operands at the
# 0x7fffffff / 0x80000000 / 0xffffffff boundaries, register and immediate
# forms, with junk in the high halves of both inputs. Each result is stored
# to the stack and compared in the program with the value below; a wrong one
# jumps to a division by zero, so the case faults instead of exiting. The
# VM must exit (the listing of `sbpf-difftest --regressions` shows the
# status), and the model must agree with it on every step.
import json, os, struct, sys

OUT = sys.argv[1]
os.makedirs(OUT, exist_ok=True)
for f in os.listdir(OUT):
    os.remove(os.path.join(OUT, f))

M32, M64 = (1 << 32) - 1, (1 << 64) - 1
STACK = 0x200000000


def I(opc, dst=0, src=0, off=0, imm=0):
    return struct.pack('<BBhi', opc, dst | (src << 4), off, imm - (1 << 32) if imm >= 1 << 31 else imm)


def LDDW(dst, v):
    return struct.pack('<BBhI', 0x18, dst, 0, v & M32) + struct.pack('<BBhI', 0, 0, 0, v >> 32)


def sext(v):
    return (v | ~M32) & M64 if v >> 31 else v


def s32(v):
    return v - (1 << 32) if v >> 31 else v


# op code (high nibble) -> (name, extension, 32-bit result of a, b)
OPS = {
    0x0: ('add32', 'sext', lambda a, b: (a + b) & M32),
    0x1: ('sub32', 'sext', lambda a, b: (a - b) & M32),
    0x2: ('mul32', 'sext', lambda a, b: (a * b) & M32),
    0x3: ('div32', 'zext', lambda a, b: a // b),
    0x4: ('or32', 'zext', lambda a, b: a | b),
    0x5: ('and32', 'zext', lambda a, b: a & b),
    0x6: ('lsh32', 'zext', lambda a, b: (a << (b % 32)) & M32),
    0x7: ('rsh32', 'zext', lambda a, b: a >> (b % 32)),
    0x8: ('neg32', 'zext', lambda a, b: -a & M32),
    0x9: ('mod32', 'zext', lambda a, b: a % b),
    0xa: ('xor32', 'zext', lambda a, b: a ^ b),
    0xb: ('mov32', 'zext', lambda a, b: b),
    0xc: ('arsh32', 'zext', lambda a, b: (s32(a) >> (b % 32)) & M32),
}
BOUNDS = [0x7fffffff, 0x80000000, 0xffffffff]
HI_DST, HI_SRC = 0xdeadbeef, 0x12345678

for op, (name, ext, f) in OPS.items():
    checks = []  # (instructions computing r1, expected r1)
    pairs = [(a, b) for a in BOUNDS for b in BOUNDS]
    if name == 'neg32':
        pairs = [(a, 0) for a in BOUNDS]
    for a, b in pairs:
        dst = (HI_DST << 32) | a
        forms = []
        if name != 'neg32':
            forms.append(('reg', b, [LDDW(1, dst), LDDW(2, (HI_SRC << 32) | b), I(op << 4 | 0x0c, 1, 2)]))
        # The verifier rejects shift immediates >= 32: use the count mod 32.
        bi = b % 32 if name in ('lsh32', 'rsh32', 'arsh32') else b
        forms.append(('imm', bi, [LDDW(1, dst), I(op << 4 | 0x04, 1, 0, 0, bi)]))
        for form, bb, prog in forms:
            v = f(a, bb)
            checks.append((prog, sext(v) if ext == 'sext' else v, f'{form} {a:#x},{bb:#x} -> {(sext(v) if ext == "sext" else v):#x}'))
    # Layout: per check, its instructions, `stxdw [r10 - 8k], r1`, `lddw r3,
    # expected` and `jne r1, r3, fail`; then `mov r0, r1; exit`; then fail:
    # `mov r9, 0; div r0, r9; exit`.
    slots = []
    jumps = []
    for k, (prog, want, _) in enumerate(checks):
        for p in prog:
            slots += [p[i:i + 8] for i in range(0, len(p), 8)]
        slots.append(I(0x7b, 10, 1, -8 * (k + 1)))
        slots += [LDDW(3, want)[:8], LDDW(3, want)[8:]]
        jumps.append(len(slots))
        slots.append(None)
    slots += [I(0xbf, 0, 1), I(0x95)]
    fail = len(slots)
    slots += [I(0xb7, 9), I(0x3f, 0, 9), I(0x95)]
    for j in jumps:
        slots[j] = I(0x5d, 1, 3, fail - j - 1)
    regs = [0] * 11
    regs[10] = STACK + 4096
    case = dict(
        name=f'alu32-{name}-{ext}',
        note=f'ALU32 extension anchor: {name} {"sign" if ext == "sext" else "zero"}-extends its 32-bit result '
             f'(solana-sbpf 0.23.0, V3). Results (high halves of the inputs {HI_DST:#x} / {HI_SRC:#x}): '
             + '; '.join(c[2] for c in checks),
        text=b''.join(slots).hex(), rodata='', entry=0, cu=1000, regs=regs,
        regions=[dict(vaddr=STACK, len=8192, writable=True, data='')], full_mem=True)
    with open(os.path.join(OUT, f'alu32-{name}-{ext}.json'), 'w') as fh:
        json.dump(case, fh, indent=2)
        fh.write('\n')
print(f'wrote {len(OPS)} cases to {OUT}')
