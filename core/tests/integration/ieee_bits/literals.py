"""Check decimal rounding, static scope and nested floating expressions."""
import ctypes as C
import json
import struct
import subprocess

from native import CORE, NATIVE, export, library, run


def static_scope(work):
    src = work/'scope.vive'
    for expr in ('x + 1.0', 'read()?', '1.0 % 2.0', '0x1 + 2.0'):
        src.write_text(f'fn read() -> v:f64 = 0.0\nfn use(x:f64) -> v:f64 = static({expr})\n')
        p = subprocess.run([NATIVE, 'export', src, 'use', 'vive_use'], capture_output=True)
        assert p.returncode and b'static expects decimal literals' in p.stderr, p.stderr
    for expr in ('7 / 2', '0x20', 'u32(3)'):
        src.write_text(f'fn use() -> v:f32 = {expr}\n')
        p = subprocess.run([NATIVE, 'export', src, 'use', 'vive_use'], capture_output=True)
        assert p.returncode != 0 and b'expected' in p.stderr, p.stderr
    for name in ('static', 'f32', 'sqrt', 'fma'):
        src.write_text(f'fn {name}(x:word) -> n:word = x + 1\nfn shadow() -> n:word = {name}(2)?\n')
        assert json.loads(subprocess.check_output([NATIVE, 'reference', src, 'shadow']))['result'] == 3
    src.write_text('fn sqrt(x:word) -> n:word = x + 1\nfn use() -> v:f64 = static(sqrt(2))\n')
    p = subprocess.run([NATIVE, 'export', src, 'use', 'vive_use'], capture_output=True)
    assert p.returncode and b'static expects decimal literals' in p.stderr, p.stderr
    src.write_text("""arithmetic checked ambient
fn constant() -> bits:word
  let x:f32 = static(fma(1.0001220703125, 0.9998779296875, -sqrt(1)))
  return x.bits
""")
    # The product alone rounds to 1. Only a fused step retains -2^-26.
    assert json.loads(subprocess.check_output([NATIVE, 'reference', src, 'constant']))['result'] == 0xb2800000
    src.write_text("""type Sample = f32
private fn square_add<T:float>(x k:T) -> out:T = fma(x, x, k)
fn probe() -> bits:word
  let x:Sample = 3
  return square_add(x, -static(16777216 + 1) + 16777216).bits
""")
    # The first argument fixes binary32, so the second rounds to zero.
    assert json.loads(subprocess.check_output([NATIVE, 'reference', src, 'probe']))['result'] == 0x41100000


def literals(work):
    # Constructing a constant must preserve a worker's fault-free contract.
    (work/'pair.vive').write_text('fn pair -> a b:f32\n  a = 1.0\n  b = -2.5\n')
    manifest = work/'vive.toml'
    manifest.write_text('[package]\nlanguage="1"\nname="pair"\nversion="1"\nsources=["pair.vive"]\n'
                        '[exports]\npair="vive_pair"\n')
    contract = subprocess.check_output([CORE/'.lake/build/bin/vive', 'package', 'contract',
                                        manifest, '--cache', work/'cache'])
    assert {'withoutRefusal', 'faultFree'} <= set(json.loads(contract)['pair']['ensures'])
    # The first two round to opposite sides of a binary32 midpoint even
    # though they round to the same binary64 value.
    cases = [
        (32, "1.000000059604644775390625", 0x3f800000),
        (32, "1.00000005960464477539062500001", 0x3f800001),
        (32, "7.01e-46", 1),
        (32, "18014399583223809", 0x5a800001),
        (64, "9.6", 0x4023333333333333),
        (64, "5E-324", 1),
        (64, "-0.0", 1 << 63),
        (64, "-1e-999999999", 1 << 63),
        (64, "1e+999999999", 0x7ff0000000000000),
    ]
    source = work/'literals.vive'
    source.write_text("""type Sample = f32

fn convert raw:word -> wide direct twice literal:word
  n := i64.from_bits(raw)
  x := f64(n)
  y := Sample(n)
  z := f32(x)
  k := f32(18014399583223809)
  return x.bits, y.bits, z.bits, k.bits

private fn replace(edit x:f32) -> value:f32
  x = 4
  return 49

fn composed(a b c:f32) -> fused separate root:word
  sum := a * b + c
  let x:f32 = 3
  return fma(a, b, c).bits, sum.bits, sqrt(fma(x, sqrt(replace(edit x)?), x)).bits

private fn identity<T>(item:T) -> value:T
  return item

fn contextual(x:f32) -> rounded left right sign zero overflow quotient:word
  let large:f32 = identity(18014399583223809)?
  a := (1 + 0.5) + x
  b := identity<f32>(x)? * 2
  let negative:f64 = -17
  let minus_zero:f64 = -0
  let too_large:f32 = 1000000000000000000000000000000000000000
  return large.bits, a.bits, b.bits, negative.bits, minus_zero.bits, too_large.bits, 7 / 2
""" + ''.join(f"""private ambient formula{i} f{w}.native_expr x0 * {x}
fn pair{i} x:f{w} -> a b:word
  product = {x} * x
  let native:f{w}
  invoke formula{i} x native ?
  return product.bits, native.bits
""" for i, (w, x, _) in enumerate(cases)))
    export(source, work, '--trust-foreign-module', source)
    return cases


def check(work):
    static_scope(work)
    cases = literals(work)
    lib = library(work)
    for i, (width, literal, expected) in enumerate(cases):
        fn = getattr(lib, f'vive_pair{i}')
        fn.argtypes = [C.c_uint32 if width == 32 else C.c_uint64, *[C.POINTER(C.c_uint64)]*2]
        fn.restype = C.c_bool
        a, b = C.c_uint64(), C.c_uint64()
        assert fn(0x3f800000 if width == 32 else 0x3ff0000000000000, a, b)
        assert a.value == b.value == expected, (literal, hex(a.value), hex(b.value))
    # 2^54 + 2^30 + 1 rounds above the binary32 halfway point.
    # Rounding via binary64 first loses the final bit.
    values = [C.c_uint64() for _ in range(7)]
    lib.vive_contextual.argtypes = [C.c_uint64] + [C.POINTER(C.c_uint64)] * len(values)
    lib.vive_contextual.restype = C.c_bool
    assert lib.vive_contextual(0x3f800000, *(C.byref(x) for x in values))
    assert [v.value for v in values] == [
        0x5a800001, 0x40200000, 0x40000000, 0xc031000000000000, 1 << 63, 0x7f800000, 3
    ]
    lib.vive_composed.argtypes = [C.c_uint32] * 3 + [C.POINTER(C.c_uint64)] * 3
    lib.vive_composed.restype = C.c_bool
    assert lib.vive_composed(0x3f800400, 0x3f7ff800, 0xbf800000, *(C.byref(x) for x in values[:3]))
    # Reading 3 before the edit and 4 afterward gives sqrt(3 * 7 + 4).
    assert [v.value for v in values[:3]] == [0xb2800000, 0, 0x40a00000]
    values = values[:4]
    lib.vive_convert.argtypes = [C.c_uint64] + [C.POINTER(C.c_uint64)] * len(values)
    lib.vive_convert.restype = C.c_bool
    for n, direct, twice in [(-(1 << 63), 0xdf000000, 0xdf000000),
                              (18014399583223809, 0x5a800001, 0x5a800000)]:
        assert lib.vive_convert(n, *(C.byref(x) for x in values))
        wide = int.from_bytes(struct.pack('<d', float(n)), 'little')
        assert [v.value for v in values] == [wide, direct, twice, 0x5a800001]


if __name__ == '__main__':
    run(check)
