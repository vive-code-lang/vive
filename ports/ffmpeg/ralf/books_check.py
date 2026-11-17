"""Compare every RALF decode-table cell with the pinned FFmpeg constructor."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from upstream.avclient import client_link


def check(stock, core, native, cc):
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        source = d/'book.c'
        with source.open('w') as output:
            subprocess.run([native,'export',HERE/'books.vive','ralf_build','vive_ralf_build'],
                           stdout=output,check=True)
        command = client_link(stock)
        command[0] = cc
        command[command.index("ffprobe_g")] = d/'check'
        command[1:1] = ["-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                        "-I",stock,"-I",(stock/'src').resolve(),"-I",core/'runtime',
                        HERE/'books_oracle.c',source]
        subprocess.run(command,cwd=stock,check=True)
        subprocess.run([d/'check'],check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock",type=Path,required=True)
    parser.add_argument("--core",type=Path,default=HERE.parents[2]/'core')
    parser.add_argument("--native-c",type=Path)
    parser.add_argument("--cc",default="clang")
    args = parser.parse_args()
    core = args.core.resolve()
    check(args.stock.resolve(),core,args.native_c or core/'.lake/build/bin/nativeC',args.cc)
