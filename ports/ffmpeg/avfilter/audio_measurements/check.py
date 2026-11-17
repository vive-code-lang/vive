"""Compare both registered audio measurements and their live filter contexts."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from . import silence_check, volume_check

HERE = Path(__file__).resolve().parent


def observations(build, source, target):
    rules = ("$(out): $(source) $(FF_DEP_LIBS)\n"
             "\t$(CC) $(CCFLAGS) $(LDFLAGS) $(LDEXEFLAGS) -o $@ $(source) $(FF_DEP_LIBS) $(FF_EXTRALIBS)\n")
    subprocess.run(["make", "-s", "-C", build, "-f", "Makefile", "-f", "-",
                    f"out={target}", f"source={source}", target], input=rules, text=True, check=True)
    result = subprocess.run([target], check=True, capture_output=True)
    return result.stdout, silence_check.EVENT.findall(result.stderr)


def check(stock, selected, native=False):
    volume_check.check(stock, selected)
    silence_check.check(stock, selected)
    if native:
        with tempfile.TemporaryDirectory() as scratch:
            for fixture in ("volume_population", "silence_rate"):
                source = HERE / (fixture + ".c")
                stock_output, selected_output = (
                    observations(exe.resolve().parent, source, Path(scratch) / f"{fixture}-{i}")
                    for i, exe in enumerate((stock, selected)))
                if not stock_output[0] or stock_output != selected_output:
                    raise ValueError(f"{fixture}: registered filter observations differ")
                print(f"{fixture}: {len(stock_output[0].splitlines())} matching observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--native", action="store_true",
                        help="also compile the live rate and long-stream fixtures against both build trees")
    args = parser.parse_args()
    check(args.stock, args.selected, args.native)
