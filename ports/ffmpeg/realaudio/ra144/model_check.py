"""Compare the integer RA144 model and persistent subblock state with pinned libavcodec."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0,str(PORT))
from native_exports import export_sources
from upstream.avclient import client_link


def check(stock, core, native, cc):
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        sources = export_sources(native,out,[(HERE/"model.vive",["ra144_sqrt","ra144_irms","ra144_eval_refl","ra144_prepare"]),
                                             (HERE/"synthesis.vive",["ra144_subblock"])])
        # Exercise CONFIG_FTRAPV's extra multiply-overflow test with the same
        # unmodified routine. The ordinary path is linked from stock libavcodec.
        body = (stock/"src/libavcodec/ra144.c").read_text()
        start = body.index("int ff_eval_refl(")
        stop = body.index("\n}",start)+2
        oracle = out/"trap.c"
        oracle.write_text('#include "config.h"\n#undef CONFIG_FTRAPV\n#define CONFIG_FTRAPV 1\n'
                          '#include "libavcodec/ra144.h"\n#include "libavutil/common.h"\n'
                          '#define ff_eval_refl ra144_trap_refl\n' + body[start:stop]+"\n")
        command=client_link(stock)
        command[0]=cc
        command[command.index("ffprobe_g")]=out/"model-check"
        command[1:1]=["-std=c17","-O2","-DHAVE_AV_CONFIG_H","-DBUILDING_avcodec",
                       "-I",stock,"-I",(stock/"src").resolve(),"-I",core/"runtime",
                       HERE/"model_oracle.c",oracle,*sources]
        subprocess.run(command,cwd=stock,check=True)
        subprocess.run([out/"model-check"],check=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--core",type=Path,default=PORT.parents[1]/"core")
    p.add_argument("--native-c",type=Path)
    p.add_argument("--cc",default="clang")
    a=p.parse_args(); core=a.core.resolve()
    check(a.stock.resolve(),core,a.native_c or core/".lake/build/bin/nativeC",a.cc)
