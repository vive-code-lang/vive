"""Compare the emitted C with the same C using an empty-struct extension."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def compare(out, runtime):
    out = out.resolve()
    folder = out / "layout"
    folder.mkdir(exist_ok=True)

    def cmd(*argv):
        return subprocess.check_output(argv, cwd=folder, text=True)

    report = {}
    for entry in ("pair", "recover"):
        src = (out / f"{entry}.c").read_text()
        zero = re.sub(r"(\w+)\.unused = 0;", r"\1 = (__typeof__(\1)){};", src.replace("unsigned char unused;", ""))
        types = re.findall(r"^} (vv_type_\d+);$", src, re.MULTILINE)
        for cc in ("gcc-13", "clang-18"):
            records, variants = {}, {}
            for arm, body in (("actual", src), ("zero", zero)):
                name = f"{cc}-{entry}-{arm}"
                (folder / f"{name}.c").write_text(body)
                cmd(cc, "-O3", "-std=gnu11", f"-I{runtime}", "-c", f"{name}.c", "-o", f"{name}.o")
                cmd("objcopy", "-O", "binary", "--only-section=.text", f"{name}.o", f"{name}.text")
                relocations = [line for line in cmd("objdump", "-r", "-j", ".text", f"{name}.o").splitlines()
                               if re.match(r"^[0-9a-f]{8,}", line)]
                section = (folder / f"{name}.text").read_bytes()
                variants[arm] = (section, relocations)
                (folder / "sizes.c").write_text(f'#include <stdio.h>\n#include "{name}.c"\nint main(void) {{\n' +
                    "".join(f'printf("%zu\\n", sizeof({ty}));\n' for ty in types) + "}\n")
                cmd(cc, "-O3", "-std=gnu11", f"-I{runtime}", "-ffunction-sections", "sizes.c", "-Wl,--gc-sections", "-o", "sizes")
                sizes = list(map(int, cmd(str(folder / "sizes")).splitlines()))
                records[arm] = {"types": dict(zip(types, sizes)), "text_bytes": len(section), "relocations": relocations}
            records["same_machine_text_and_relocations"] = variants["actual"] == variants["zero"]
            report[f"{cc}/{entry}"] = records
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, help="directory populated by check.py")
    p.add_argument("runtime", type=Path, help="Core runtime headers used for that build")
    args = p.parse_args()
    compare(args.out, args.runtime.resolve())
