"""Build a source-level decimal counting control with the measured native build flags."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SYMBOL = "vive_bench_format_checksum_prefix"
PAIR_WRITER = """write:
  lt rest 10 -> final_digit pair
pair:
  divmod rest digit rest 100 ?
  divmod pad digit digit 10 ?
  add pad pad 48
  shl pad pad 8
  add digit digit 48
  add digit digit pad
  sub walk walk 2
  bytes.write dst walk u16be digit ?
  eq rest 0 -> delimiter write
final_digit:
  sub walk walk 1
  add digit rest 48
  bytes.write dst walk u8 digit ?
  jump delimiter
"""


def width_tree(low, high, label):
    if low == high:
        return f"{label}:\n  add digits negative {low}\n  jump padded\n"
    middle = (low+high)//2
    left, right = f"digits_{low}_{middle}", f"digits_{middle+1}_{high}"
    branch = f"{label}:\n  lt value {10**middle} -> {left} {right}\n"
    return branch+width_tree(low,middle,left)+width_tree(middle+1,high,right)


def issue(native, directory, method):
    declaration = (HERE.parent/"source/frame.vive").read_text().split("\nproc framehash_record ",1)[1]
    program = directory/"frame.vive"
    field = (HERE/"shared_count.vive").read_text()
    if method in ("threshold_count","paired_digits"):
        start = field.index("\ncount:\n")+1
        end = field.index("padded:\n")
        field = field[:start]+width_tree(1,19,"count")+field[end:]
    if method == "paired_digits":
        start = field.index("\nwrite:\n")+1
        end = field.index("delimiter:\n")
        field = field[:start]+PAIR_WRITER+field[end:]
    program.write_text(field+"\nproc framehash_record "+declaration)
    subprocess.run([native,"export-many",program,directory,"framehash_record",SYMBOL],check=True)
    return directory/(SYMBOL+".c")


def build(unit, native_build, directory, method):
    kernel = native_build/"native/format_checksum_prefix"
    commands = json.loads((kernel/"commands.json").read_text())
    compile_command = next(row for row in commands if any(Path(arg).name=="after.c" for arg in row))
    link_command = next(row for row in commands if any(Path(arg).name in ("after.so","after.dylib") for arg in row))
    suffix = Path(link_command[-1]).suffix
    library = directory/(method+suffix)
    replacements = {"after.c":unit, "after.o":directory/(method+".o"), "after"+suffix:library}
    for command in (compile_command,link_command):
        subprocess.run([replacements.get(Path(arg).name,arg) for arg in command],check=True)
    return library


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--issuer",type=Path,help="post-unification nativeC")
    inputs.add_argument("--c",type=Path,help="C already issued by this control")
    parser.add_argument("--method",choices=("shared_count","threshold_count","paired_digits"),default="shared_count")
    parser.add_argument("--built",type=Path,required=True,help="native framehash prefix check directory")
    parser.add_argument("--out",type=Path,required=True)
    args = parser.parse_args()
    directory = args.out.resolve()
    directory.mkdir(parents=True,exist_ok=True)
    print(build(args.c or issue(args.issuer,directory,args.method),args.built.resolve(),directory,args.method))


if __name__=="__main__":
    main()
