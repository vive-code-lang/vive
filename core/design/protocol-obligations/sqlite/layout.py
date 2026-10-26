"""Measure each generated client's C layouts, machine text and imports on Linux."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def measure(out, runtime):
    folder = out / "layout"
    folder.mkdir(exist_ok=True)

    def cmd(*argv):
        return subprocess.check_output(argv, cwd=folder, text=True)

    report = {}
    for entry in ("pair", "recover", "deeper"):
        source = out / f"{entry}.c"
        types = re.findall(r"^} (vv_type_\d+);$", source.read_text(), re.MULTILINE)
        (folder / "sizes.c").write_text(
            f'#include <stdio.h>\n#include "../{entry}.c"\nint main(void) {{\n' +
            "".join(f'printf("%zu\\n", sizeof({ty}));\n' for ty in types) + "}\n")
        for cc in ("gcc-13", "clang-18"):
            flags = (cc, "-O3", "-std=c11", f"-I{runtime}")
            name = f"{cc}-{entry}"
            cmd(*flags, "-c", source, "-o", f"{name}.o")
            cmd("objcopy", "-O", "binary", "--only-section=.text", f"{name}.o", f"{name}.text")
            cmd(*flags, "-ffunction-sections", "sizes.c", "-Wl,--gc-sections", "-o", "sizes")
            sizes = list(map(int, cmd(str(folder / "sizes")).splitlines()))
            imports = [line.split()[-1] for line in cmd("nm", "-u", f"{name}.o").splitlines()]
            report[name] = {"types": dict(zip(types, sizes)), "text_bytes": (folder / f"{name}.text").stat().st_size,
                            "undefined": imports}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, help="directory populated by check.py")
    p.add_argument("runtime", type=Path, help="runtime headers used for that build")
    args = p.parse_args()
    measure(args.out.resolve(), args.runtime.resolve())
