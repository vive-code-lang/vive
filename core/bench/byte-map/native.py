"""Check map exports on mixed endian layouts, misaligned views and partial writes."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = (1 << 64) - 1
LAYOUTS = [(f"u{8 * n}" + suffix, n, order) for n in (1, 2, 3, 4, 6, 8)
           for suffix, order in ([("", "little")] if n == 1 else [("le", "little"), ("be", "big")])]
MAPPER = """import lookup as cache
proc transform in x:word ok = err =
  locals held:owner
  eq x 13 -> refuse check
refuse:
  set x 77
  return err
check:
  eq x 17 -> die normal
die:
  owner.new held 1 else refuse
  fault
normal:
  add x x 1
  return ok
end
pub map partial_table u16le u8 cache.transform
"""

LOOKUP = """pub proc transform in x:word ok = err =
  tabulate u8 4
  lt x 4 -> small wide
wide:
  set x 256
small:
  return ok
end
"""

CAPTURE = """
proc captured in x:word arg:word ok = err =
  locals held:owner
  eq x 13 -> refused possible_fault
possible_fault:
  eq x 17 -> fatal apply
fatal:
  owner.new held 1 else refused
  fault
apply:
  add x x arg
  set arg 0
  return ok
refused:
  set x 21
  set arg 0
  return err
end
pub map captured_output u8 u16be captured with word
pub map inplace_unary inplace u16be transform
proc lookup in x:word table:bytes ok = err =
  locals value:word
  bytes.load value table x ?
  set x value
  return ok
end
pub map lookup_output u8 u8 lookup with bytes
pub map lookup_inplace inplace u8 lookup with bytes
pub map lookup_words inplace u16be lookup with bytes
proc toggle in sample:word bias:word ok = err =
  xor sample sample bias
  return ok
end
proc cancel in sample:word bias:word ok = err =
  xor sample sample bias
  xor sample sample bias
  return ok
end
pub map toggle32 u32le u32be toggle with word
pub map cancel32 u32le u32be cancel with word
"""


def source_and_cases():
    maps, branches, cases = [], [], []
    for lname, a, in_order in LAYOUTS:
        for rname, b, out_order in LAYOUTS:
            mode = len(maps)
            name = f"map_{lname}_{rname}"
            maps.append(f"pub map {name} {lname} {rname} transform")
            branches.append(f"  eq mode {mode} -> use_{mode} next_{mode}\nuse_{mode}:\n"
                            f"  call {name} src dst out -> done refused\nnext_{mode}:")
            for values, trim, cap in [
                ([], 0, 1), ([2, 3, 4], 0, 3 * b + 1), ([2, 3, 4], 0, 3 * b - 1),
                ([2, 13, 9], 0, 3 * b), ([2, 17, 9], 0, 3 * b),
                ([(1 << (a * 8)) - 1], 0, b), ([2, 7], int(a != 1), 2 * b),
                ([int.from_bytes(bytes(range(1, a + 1)), in_order)], 0, b),
            ]:
                src = b"".join(x.to_bytes(a, in_order) for x in values)
                src = src[:len(src) - trim]
                output = bytearray([231] * cap)
                if len(src) % a or len(src) // a > cap // b:
                    result = MAX - 1
                else:
                    for i, x in enumerate(values):
                        if x in (13, 17) or ((x + 1) & MAX) >= 1 << (8 * b):
                            result = MAX if x == 17 else MAX - 1
                            break
                        output[i*b:(i+1)*b] = ((x + 1) & MAX).to_bytes(b, out_order)
                    else:
                        result = len(values) * b
                cases.append((mode, src, output, result))
    program = MAPPER + "\n".join(maps) + "\npub proc exercise in src:bytes dst:mutbytes mode:word out?:word ok = out err =\n"
    program += "\n".join(branches) + f"\nrefused:\n  set out {MAX-1}\ndone:\n  return ok\nend\n"
    return program, cases


def inplace_source_and_cases():
    maps, branches, cases = [], [], []
    for mode, (layout, width, order) in enumerate(LAYOUTS):
        name = f"update_{layout}"
        maps.append(f"pub map {name} inplace {layout} captured with word")
        branches.append(f"  eq mode {mode} -> use_{mode} next_{mode}\nuse_{mode}:\n"
                        f"  call {name} plane context out -> done refused\nnext_{mode}:")
        limit = 1 << (8 * width)
        for words, trim, context in [
            ([], 0, 5), ([2, 3, 4], 0, 5), ([2, 7], int(width != 1), 5),
            ([2, 13, 9], 0, 5), ([2, 17, 9], 0, 5), ([2, limit - 1, 1], 0, 5),
            ([1, 2, 3], 0, MAX), ([int.from_bytes(bytes(range(1, width + 1)), order)], 0, 5),
        ]:
            src = b"".join(x.to_bytes(width, order) for x in words)
            src = src[:len(src) - trim]
            expected = bytearray(src)
            status = "err" if trim else str(len(src))
            if not trim:
                for i, x in enumerate(words):
                    value = (x + context) & MAX
                    if x in (13, 17) or value >= limit:
                        status = "fault" if x == 17 else "err"
                        break
                    expected[i*width:(i+1)*width] = value.to_bytes(width, order)
            cases.append((name, mode, src, expected, context, status))
    program = CAPTURE + "\n".join(maps) + "\npub proc exercise_inplace in plane:mutbytes mode:word context:word out?:word ok = out err =\n"
    program += "\n".join(branches) + "\nrefused:\n  set out context\ndone:\n  return ok\nend\n"
    return program, cases


def cbytes(bs):
    return "{" + (",".join(map(str, bs)) or "0") + "}"


def csv(bs):
    return ",".join(map(str, bs)) or "-"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    program, cases = source_and_cases()
    updates, inplace = inplace_source_and_cases()
    with tempfile.TemporaryDirectory() as folder:
        temp = Path(folder)
        source = temp / "maps.vive"
        (temp / "lookup.vive").write_text(LOOKUP)
        source.write_text(program + updates)
        rows = []
        for mode, src, dst, result in cases:
            layouts = (LAYOUTS[mode // len(LAYOUTS)][0], LAYOUTS[mode % len(LAYOUTS)][0])
            status = {MAX: "fault", MAX - 1: "err"}.get(result, str(result))
            rows.append(f"map_{layouts[0]}_{layouts[1]} {csv(src)} {csv(dst)} {status}")
        rows.append("partial_table 3,0,4,0 3,231,231 err")
        rows.extend(f"{name} {csv(src)} {csv(dst)} {status} {context}"
                    for name, _, src, dst, context, status in inplace)
        rows += ["captured_output 1,2 0,6,0,7 4 5", "inplace_unary 0,1,0,2 0,2,0,3 4"]
        rows += ["toggle32 1,0,0,0 128,0,0,1 4 2147483648", "toggle32 - - 0 4294967296",
                 "toggle32 1,0,0,0 231,231,231,231 err 4294967296", "cancel32 1,0,0,0 0,0,0,1 4 4294967296"]
        rows += ["lookup_output 2,0 14,10 2 10,12,14", "lookup_output 1,3 12,231 err 10,12,14",
                 "lookup_inplace 2,0 14,10 2 10,12,14", "lookup_inplace 1,3 12,3 err 10,12,14",
                 "lookup_words 0,2,0,1 0,14,0,12 4 10,12,14", "lookup_words 0,1,0,3 0,12,0,3 err 10,12,14",
                 "lookup_words 0,1,0 0,1,0 err 10,12,14"]
        expected = temp / "reference.txt"
        expected.write_text("\n".join(rows))
        subprocess.run(["lake", "env", "lean", "--run", HERE / "Compare.lean", source, expected],
                       cwd=CORE, check=True)
        units = []
        for name in ("exercise", "partial_table", "exercise_inplace", "captured_output", "inplace_unary",
                     "map_u24be_u24le", "lookup_output", "lookup_inplace", "lookup_words", "toggle32", "cancel32"):
            unit = temp / f"{name}.c"
            with unit.open("w") as stream:
                subprocess.run([args.bin_dir / "nativeC", "export", source, name, "vive_" + name],
                               stdout=stream, check=True)
            units.append(unit)
        (temp / "cases.inc").write_text("\n".join(
            f"{{{mode},{len(src)},{len(dst)},{cbytes(src)},{cbytes(dst)},UINT64_C({result})}},"
            for mode, src, dst, result in cases))
        (temp / "inplace.inc").write_text("\n".join(
            f"{{{mode},{len(src)},UINT64_C({context}),{cbytes(src)},{cbytes(dst)},"
            f"{int(status != 'fault')},UINT64_C({MAX if status == 'fault' else context if status == 'err' else status})}},"
            for _, mode, src, dst, context, status in inplace))
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        for extra in ([], ["-U__BYTE_ORDER__"]):
            exe = temp / "verify"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, *extra, "-I", CORE / "runtime",
                            "-I", temp, *units, HERE / "host.c", "-o", exe], check=True)
            subprocess.run([exe], check=True)
    print(f"native/reference: {len(cases)} two-view and {len(inplace)} captured in-place cases matched, "
          "with native and portable byte order")


if __name__ == "__main__":
    main()
