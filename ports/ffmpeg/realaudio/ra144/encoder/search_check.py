"""Compare near-tied codebook searches with the original FFmpeg encoder."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from native_exports import export_sources
from upstream.avclient import client_link
from upstream.native_probe import compile_unit


def check(stock, native):
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        search = HERE / "search.vive"
        generated, = export_sources(native, out, [(search, ("ra144_search",))], grants=[
            "--trust-foreign-module", search, "--trust-foreign-module", PORT / "celp/synthesis.vive"])
        stock_obj = out / "oracle.o"
        compile_unit(stock, "libavcodec/ra144enc.c", HERE / "search_oracle.c", stock_obj)
        command = client_link(stock)
        program = out / "search-check"
        command[command.index("ffprobe_g")] = program
        command[1:1] = ["-std=c11", "-O3", "-fno-math-errno", "-fno-signed-zeros",
                        "-I", CORE / "runtime", generated, stock_obj]
        subprocess.run(command, cwd=stock, check=True)
        subprocess.run([program], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    args = parser.parse_args()
    check(args.stock.resolve(), args.native_c.resolve())
