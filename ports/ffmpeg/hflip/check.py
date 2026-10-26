"""Export the checked row and compare it to a scalar oracle at guard pages."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c",type=Path,default=CORE/".lake/build/bin/nativeC")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize",action="store_true")
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-hflip-row-") as temporary:
        tmp = Path(temporary)
        unit = tmp/"hflip.c"
        with unit.open("wb") as out:
            subprocess.run([a.native_c.resolve(),"export",HERE.parent/"hflip.vive","hflip_row","vive_hflip_row"],
                           stdout=out,check=True)
        flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"] if a.sanitize else []
        binary = tmp/"rows"
        subprocess.run([a.cc,"-std=c11","-O3",*flags,"-I",CORE/"runtime",unit,HERE/"check.c","-o",binary],check=True)
        subprocess.run([binary],check=True)


if __name__ == "__main__":
    main()
