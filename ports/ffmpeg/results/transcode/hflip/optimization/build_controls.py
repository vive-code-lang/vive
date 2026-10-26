"""Build the frozen ordinary and C controls plus a reverse-map source for the registered app."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from bench_control import NATIVE, RELEASE, build

C_REVISION = "a6641913c825a7ade4c8180b6729bba1cdb4bcd6"


def emit(native, source, c):
    with c.open("wb") as out:
        subprocess.run([native, "export", source, "hflip_row", "vive_hflip_row"], stdout=out, check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--ordinary-native", type=Path, default=NATIVE)
    p.add_argument("--reverse-native", type=Path, required=True)
    p.add_argument("--reverse-source", type=Path, default=PORT / "hflip.vive")
    p.add_argument("--all-profiles", action="store_true", help="also relink diagnostic and sanitized CLI clients")
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    sources = {"published": RELEASE / "ports/ffmpeg/hflip.vive", "ordinary": HERE / "bounded.vive",
               "packed4": HERE / "packed4.vive", "reverse": a.reverse_source.resolve()}
    for name, source in sources.items():
        emit(a.reverse_native.resolve() if name == "reverse" else a.ordinary_native.resolve(),
             source, out / (name + ".c"))
    frozen_c = subprocess.check_output(["git", "-C", PORT, "show", C_REVISION + ":ports/ffmpeg/authoring/hflip/first.c"])
    (out / "independent.c").write_bytes(frozen_c)
    profiles = ["public"]
    if a.all_profiles:
        profiles += ["diagnostic", "public-sanitized", "diagnostic-sanitized"]
    for name in ("independent", "ordinary", "packed4", "reverse"):
        for profile in profiles:
            build(out / (name + ".c"), profile, out / name / profile)
