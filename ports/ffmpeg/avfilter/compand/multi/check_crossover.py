"""Compare the checked crossover archive to the pinned FFmpeg source on the host CPU."""
from pathlib import Path
import argparse
import subprocess
import tempfile


def check(stock: Path, archive: Path):
    source = Path(__file__).with_name("crossover_check.c").resolve()
    rules = (".PHONY: crossover-check\ncrossover-check: $(FF_DEP_LIBS)\n"
             "\t$(CC) $(CCFLAGS) -DHAVE_AV_CONFIG_H $(LDFLAGS) $(LDEXEFLAGS) "
             "-I. -I\"$(SRC_PATH)\" -o \"$(PROBE)\" \"$(SOURCE)\" \"$(ARCHIVE)\" "
             "$(FF_DEP_LIBS) $(FF_EXTRALIBS)\n")
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "crossover"
        subprocess.run(["make", "-s", "-C", stock, "-f", "Makefile", "-f", "-",
                        f"PROBE={probe}", f"SOURCE={source}", f"ARCHIVE={archive.resolve()}",
                        "crossover-check"], input=rules, text=True, check=True)
        subprocess.run([probe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    parser.add_argument("archive", type=Path, help="built libvive_compand.a")
    args = parser.parse_args()
    check(args.stock, args.archive)
