"""Compare the checked channel kernel with stock FFmpeg's static decoder."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=PORT.parents[1]/"core")
    parser.add_argument("--native", type=Path)
    args = parser.parse_args()
    core, stock = args.core.resolve(), args.stock.resolve()
    native = args.native or core/".lake/build/bin/nativeC"
    with tempfile.TemporaryDirectory() as name:
        temp = Path(name)
        for module, root in ((HERE/"channel.vive", "ralf_channel_probe"), (HERE.parent/"books.vive", "ralf_build")):
            subprocess.run([native, "export-many", module, temp, root, "vive_" + root], check=True)
        command = client_link(stock)
        command[command.index("ffprobe_g")] = temp/"channel"
        command[1:1] = ["-std=c17", "-O2", "-fwrapv", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                        "-I", stock, "-I", (stock/"src").resolve(), "-I", HERE.parent, "-I", core/"runtime",
                        HERE/"channel.c", temp/"vive_ralf_channel_probe.c", temp/"vive_ralf_build.c"]
        subprocess.run(command, cwd=stock, check=True)
        subprocess.run([temp/"channel"], check=True)

if __name__ == "__main__":
    main()
