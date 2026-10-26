"""Build the standalone checked AVI container and indexed packet probe."""
import argparse
import os
from pathlib import Path
import platform
import subprocess

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[2]/"core"
EXPORTS=("avi_chunk","avi_track","avi_video","avi_pcm","avi_stream_tag","avi_packet",
         "avi_video_packet","avi_rescale","avi_idx1","avi_odml","avi_leaf","avi_super","avi_write_chunk","avi_write_idx1",
         "avi_write_leaf","avi_write_super","avi_write_odml","avi_main_values","avi_stream_values","avi_index_coverage","avi_index_bitrate")


def build(out,native,runtime,sanitize=False):
    out.mkdir(parents=True,exist_ok=True)
    generated=[]
    for name in EXPORTS:
        path=out/(name+".c")
        with path.open("wb") as f:
            subprocess.run([native,"export",HERE/"index.vive",name,"vive_"+name],stdout=f,check=True)
        generated.append(path)
    flags=["-O2","-std=c11","-ffunction-sections","-fdata-sections","-I",runtime]
    if sanitize:flags+=["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]
    cc=os.environ.get("CC","cc")
    shared=out/"media_io.o"
    subprocess.run([cc,*flags,"-Dmain=unused_media_main","-c",HERE.parent/"main.c","-o",shared],check=True)
    gc="-Wl,-dead_strip" if platform.system()=="Darwin" else "-Wl,--gc-sections"
    prog=out/"vive-avi"
    subprocess.run([cc,*flags,gc,HERE/"probe.c",HERE/"reader.c",HERE/"writer.c",HERE/"command.c",shared,
                    *generated,"-o",prog],check=True)
    return prog


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--native-c",type=Path,default=CORE/".lake/build/bin/nativeC")
    parser.add_argument("--runtime",type=Path,default=CORE/"runtime")
    parser.add_argument("--sanitize",action="store_true")
    a=parser.parse_args()
    print(build(a.out.resolve(),a.native_c.resolve(),a.runtime.resolve(),a.sanitize))
