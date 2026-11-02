#!/usr/bin/env python3
"""Run the captured integer and fallible floating zip at actual protected-page boundaries."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from frames import CACHE, save


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--sources", type=Path, help="source directory used by reservation_products/prepare.py")
    p.add_argument("--role", action="append", choices=("prior", "candidate"))
    p.add_argument("--cc", action="append", help="native C compiler, repeatable")
    p.add_argument("--cross-cc", action="append", help="static AArch64 C compiler, repeatable")
    p.add_argument("--qemu", default="qemu-aarch64", help="execute a static AArch64 product")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    sources = (args.sources or args.cache/"historical/sources").resolve()
    rows = []
    with tempfile.TemporaryDirectory(prefix="vive-masked-pages-") as temporary:
        work = Path(temporary)
        for role in args.role or ["prior", "candidate"]:
            issuer = {"prior": "da760129", "candidate": "5e8a1ae9"}[role]
            core = sources/"reservation-products/issuers"/issuer/"core"
            native = core/".lake/build/bin/nativeC"
            if not native.is_file():
                subprocess.run(["lake", "build", "nativeC"], cwd=core, check=True)
            units = []
            for name in ("captured_value", "captured_float"):
                f = work/(role+"-"+name+".c")
                f.write_bytes(subprocess.check_output([native, "export", HERE/"source/captured.vive", name, "vive_"+name],
                                                        cwd=core))
                units.append(f)
            compilers = [(cc, False) for cc in args.cc or [shutil.which("clang-18") or "clang"]]
            compilers += [(cc, True) for cc in args.cross_cc or []]
            for cc, cross in compilers:
                program = work/(role+"-"+Path(cc).name)
                flags = ["-static"] if cross else ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
                subprocess.run([cc, *flags, "-O2", "-std=c11", "-I", core/"runtime", HERE/"source/guarded.c",
                                *units, "-lm", "-o", program], check=True)
                command = [args.qemu, program] if cross else [program]
                grade = subprocess.check_output(command, env=os.environ | {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
                                                                           "UBSAN_OPTIONS": "halt_on_error=1"}).decode().strip()
                if grade != "calls=1248 refused=897 different=0":
                    raise ValueError((role, cc, grade))
                rows.append({"role": role, "issuer": issuer, "compiler": Path(cc).name, "aarch64_guest": cross,
                             "calls": 1248, "refusals": 897, "wrong_output_prefixes": 0})
    save({"rows": rows, "exported_units": 2 * len(args.role or ["prior", "candidate"])}, args.out)
    print(f"{sum(x['calls'] for x in rows)} protected calls, {sum(x['refusals'] for x in rows)} exact refused prefixes")


if __name__ == "__main__":
    main()
