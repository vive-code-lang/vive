"""Compare a configured VVC edge provider with a matching stock decoder."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("archive_dir", type=Path, help="installed checked provider archives")
    args = parser.parse_args()
    makefile = Path(__file__).with_name("probe.mk").resolve()
    archives = sorted(args.archive_dir.resolve().glob("libvive*.a"))
    with TemporaryDirectory() as out:
        make = ["make", "-f", "Makefile", "-f", makefile, f"EDGE_OUT={out}"]
        subprocess.run([*make, "vvc-edge-oracle"], cwd=args.stock, check=True)
        subprocess.run([*make, "vvc-edge-candidate"], cwd=args.candidate, check=True)
        subprocess.run([*make, "vvc-edge-probe", "EDGE_ARCHIVES=" + " ".join(map(str, archives))],
                       cwd=args.stock, check=True)
        subprocess.run([Path(out) / "probe"], check=True)
