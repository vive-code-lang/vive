"""Run real signal, terminal, and variadic benchmark paths in stock and checked FFmpeg."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native_fixture import compare_fixture


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    args = parser.parse_args()
    print(compare_fixture(args.stock_build, args.candidate_build, "ffmpeg",
                          HERE / "process_fixture.c").decode(), end="")
    if sys.platform == "darwin":
        print("POSIX sigaction branch")
        print(compare_fixture(args.stock_build, args.candidate_build, "ffmpeg",
                              HERE / "sigaction_fixture.c").decode(), end="")
    print("Win32 console API simulation")
    print(compare_fixture(args.stock_build, args.candidate_build, "ffmpeg",
                          HERE / "windows_fixture.c", include_dirs=[HERE / "windows_fixture"]).decode(), end="")
