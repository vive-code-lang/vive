"""Compare decoded pixels on independent upstream JPEG and MPEG-family files."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

SOURCES = ("mjpeg/mjpeg_field_order.avi", "mjpegb/mjpegb_part.mov", "mxpeg/m1.mxg",
           "mpeg2/mpeg2_field_encoding.ts", "mpeg2/dvd_single_frame.vob",
           "mpeg4/demo.m4v", "mpeg4/mpeg4_sstp_dpcm.m4v", "msmpeg4v1/mpg4.avi",
           "wmv8/wmv8_x8intra.wmv")
# Auto, accurate integer, simple, FAAN and Xvid, then the three downsampled transforms.
MODES = ((0,0), (1,0), (2,0), (20,0), (14,0), (0,1), (0,2), (0,3))


def grade(stock, candidate, samples, extra=()):
    def one(source):
        results=[]
        for algo, low in MODES:
            opts=["-nostdin","-loglevel","error","-threads","1","-idct",str(algo),
                  "-lowres",str(low),"-i",source,"-map","0:v:0","-an","-frames:v","3",
                  "-fps_mode","passthrough","-threads:v","1","-c:v","rawvideo","-f","rawvideo","pipe:1"]
            x=subprocess.run([stock,*opts],capture_output=True,check=True).stdout
            y=subprocess.run([candidate,*opts],capture_output=True,check=True).stdout
            if not x or x!=y:
                raise ValueError(f"{source.name} idct={algo}, lowres={low}, bytes={len(x)}/{len(y)}")
            results.append(len(x))
        return len(results),sum(results)
    files=[samples/name for name in SOURCES]+list(extra)
    with ThreadPoolExecutor() as pool:
        rows=list(pool.map(one,files))
    return len(files),sum(n for n,_ in rows),sum(n for _,n in rows)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("stock","candidate","samples"):
        p.add_argument("--"+arg,type=Path,required=True)
    p.add_argument("--jpeg",nargs="*",type=Path,default=[])
    a=p.parse_args()
    print("files=%d runs=%d decoded_bytes=%d"%grade(a.stock,a.candidate,a.samples,a.jpeg))
