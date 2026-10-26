"""Check map exports on mixed endian layouts, misaligned views and partial writes."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = (1 << 64) - 1
LAYOUTS = [(f"u{8 * n}" + suffix, n, order) for n in (1, 2, 4, 8)
           for suffix, order in ([("", "little")] if n == 1 else [("le", "little"), ("be", "big")])]
MAPPER = """import storage
private proc transform in x:word ok = err =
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
private proc cached in x:word ok = err =
  tabulate u8 4
  lt x 4 -> small wide
wide:
  set x 256
small:
  return ok
end
map partial_table u16le u8 cached
"""


def source_and_cases():
    maps, branches, cases = [], [], []
    for lname, a, in_order in LAYOUTS:
        for rname, b, out_order in LAYOUTS:
            mode = len(maps)
            name = f"map_{lname}_{rname}"
            maps.append(f"map {name} {lname} {rname} transform")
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
    program = MAPPER + "\n".join(maps) + "\nproc exercise in src:bytes dst:mutbytes mode:word out?:word ok = out err =\n"
    program += "\n".join(branches) + f"\nrefused:\n  set out {MAX-1}\ndone:\n  return ok\nend\n"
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
    with tempfile.TemporaryDirectory() as folder:
        temp = Path(folder)
        source = temp / "maps.vive"
        source.write_text(program)
        rows = []
        for mode, src, dst, result in cases:
            layouts = (LAYOUTS[mode // len(LAYOUTS)][0], LAYOUTS[mode % len(LAYOUTS)][0])
            status = {MAX: "fault", MAX - 1: "err"}.get(result, str(result))
            rows.append(f"map_{layouts[0]}_{layouts[1]} {csv(src)} {csv(dst)} {status}")
        rows.append("partial_table 3,0,4,0 3,231,231 err")
        expected = temp / "reference.txt"
        expected.write_text("\n".join(rows))
        subprocess.run(["lake", "env", "lean", "--run", HERE / "Compare.lean", source, expected],
                       cwd=CORE, check=True)
        units = []
        for name in ("exercise", "partial_table"):
            unit = temp / f"{name}.c"
            with unit.open("w") as stream:
                subprocess.run([args.bin_dir / "nativeC", "export", source, name, "vive_" + name],
                               stdout=stream, check=True)
            units.append(unit)
        (temp / "cases.inc").write_text("\n".join(
            f"{{{mode},{len(src)},{len(dst)},{cbytes(src)},{cbytes(dst)},UINT64_C({result})}},"
            for mode, src, dst, result in cases))
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        for extra in ([], ["-U__BYTE_ORDER__"]):
            exe = temp / "verify"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, *extra, "-I", CORE / "runtime",
                            "-I", temp, *units, HERE / "host.c", "-o", exe], check=True)
            subprocess.run([exe], check=True)
    print(f"native/reference: {len(cases)} cases matched across 49 layout pairs, with native and portable byte order")


if __name__ == "__main__":
    main()
