"""Compare private slice-header admission across independently configured FFmpeg builds."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compare(stock, checked):
    recipe = ["make", "-s", "-f", "Makefile", "-f", HERE / "header_check.mk"]
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        probes = []
        for name, build in (("stock", stock), ("surface", checked)):
            obj = work / (name + ".o")
            subprocess.run([*recipe, f"PROBE_SOURCE={HERE / 'header_probe.c'}", f"PROBE_PREFIX={name}_",
                            f"PROBE_OBJ={obj}", f"PROBE_SURFACE={int(name == 'surface')}", obj], cwd=build, check=True)
            probes.append(str(obj))
        exe = work / "header-check"
        flags = subprocess.check_output([*recipe, "avc-header-provider-libs"], cwd=checked, text=True).split()
        libraries = [checked.parent / "link" / ("lib" + flag.removeprefix("-l") + ".a") for flag in flags]
        subprocess.run([*recipe, f"CHECK_SOURCE={HERE / 'header_check.c'}", f"CHECK_OBJECTS={' '.join(probes)}",
                        f"CHECK_BIN={exe}", f"CHECK_LIBS={' '.join(map(str, libraries))}", exe], cwd=stock, check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    args = cli.parse_args()
    compare(args.stock.resolve(), args.checked.resolve())
