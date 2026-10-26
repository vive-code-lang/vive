"""Check reversed element order, partial output, window bounds and aliasing."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def main():
    binaries = CORE / ".lake/build/bin"
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Reverse.lean"], cwd=CORE, check=True)
    with TemporaryDirectory() as work:
        temp = Path(work)
        ident = "import storage\nproc ident in x:word ok = err =\n  return ok\nend\n"
        rejected = [
            ("map bad reverse inplace u16le ident\n", "requires a separate, disjoint destination"),
            ("map flip reverse u8 u8 ident\nproc bad in a:mutbytes out?:word ok = out err =\n"
             "  call flip a[0,4] a[4,4] out ?\n  return ok\nend\n", "duplicate slot in call"),
        ]
        for declaration, diagnostic in rejected:
            invalid = temp / "invalid.vive"
            invalid.write_text(ident + declaration)
            run = subprocess.run([binaries / "vive", "check", invalid], capture_output=True, text=True)
            assert run.returncode and diagnostic in run.stderr, run.stderr

        units = []
        for name in ("alternate", "wider", "narrow", "observed", "nested"):
            unit = temp / (name + ".c")
            units.append(unit)
            with unit.open("w") as stream:
                subprocess.run([binaries / "nativeC", "export", HERE / "reverse.vive", name, "vive_" + name],
                               stdout=stream, check=True)
        hooks = temp / "hooks.h"
        hooks.write_text("#include <stddef.h>\nvoid *count_malloc(size_t);\nvoid count_free(void *);\n"
                         "#define VV_MALLOC count_malloc\n#define VV_FREE count_free\n")
        for endian_flags in ([], ["-U__BYTE_ORDER__"]):
            host = temp / "host"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=all", *endian_flags, "-I", CORE / "runtime", "-include", hooks,
                            *units, HERE / "reverse.c", "-o", host], check=True)
            subprocess.run([host], check=True)
    print("Reverse maps passed native and portable-endian range, ownership, order and partial-output checks.")


if __name__ == "__main__":
    main()
