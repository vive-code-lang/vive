"""Compare ALS block partitioning and PCM reconstruction with unmodified FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from als.blocks.build import GROUPS
from avutil.local_exports import archive_exports
from upstream.avclient import client_link


def check(stock, core, native, cc):
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        header = HERE / "als_block_exports.h"
        (temp/header.name).write_bytes(header.read_bytes())
        library = archive_exports(temp, native, core/"runtime", cc, header.name, "libals_blocks.a", GROUPS)
        command = client_link(stock)
        command[0] = cc
        command[command.index("ffprobe_g")] = temp/"oracle"
        command[1:1] = ["-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                        "-I", str(stock), "-I", str((stock/"src").resolve()), "-I", str(HERE),
                        HERE/"oracle.c", library]
        subprocess.run(command, cwd=stock, check=True)
        subprocess.run([temp/"oracle"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=PORT.parents[1]/"core")
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    core = args.core.resolve()
    check(args.stock.resolve(), core, args.native or core/".lake/build/bin/nativeC", args.cc)
