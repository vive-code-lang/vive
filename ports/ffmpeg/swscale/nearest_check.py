"""Check independent luma/chroma point positions against stock on high-frequency color pairs."""
import argparse
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import CACHE, FORMATS, row_bytes
from geometry_check import compare, compile_resize, resize_stock

# Include both sides of the half-width dispatch threshold, one-pixel outputs,
# independent rounded x grids, non-identity y, identity rectangles, and odd source widths.
GEOMETRIES=[(4,3,1,5),(8,7,4,5),(32,11,15,7),(32,11,16,9),(32,11,17,9),
            (46,19,9,7),(64,19,5,23),(126,7,41,9),(129,13,32,7),(70,3,70,3)]


def source_image(fmt,w,h):
    rng=random.Random(2764447+w*131+h)
    stride=row_bytes(fmt,1)
    out=bytearray(stride*w*h)
    for y in range(h):
        for x in range(w):
            at=stride*(y*w+x)
            pair=rng.choice((0,1,127,128,254,255))
            values=(pair,255-pair,(97*x+79*y)&255,(51*x+17*y)&255)
            if fmt==5:
                for k,value in enumerate(values[:3]):
                    out[at+2*k:at+2*k+2]=bytes((value,rng.randrange(256)))
            else:
                out[at:at+stride]=bytes(values[:stride])
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock/ffmpeg')
    p.add_argument('--report',type=Path,required=True)
    a=p.parse_args()
    cases=[]
    with TemporaryDirectory(prefix='vive-nearest-') as temp:
        fn=compile_resize(a.native_c.resolve(),Path(temp))
        for dims in GEOMETRIES:
            sw,sh,dw,dh=dims
            for fmt in (4,5,6):
                src=source_image(fmt,sw,sh)
                expected=resize_stock(a.stock,src,fmt,dims,'neighbor')
                for padded in (False,True):compare(fn,fmt,0,dims,src,expected,padded)
                cases.append({'format':FORMATS[fmt],'geometry':dims,'oracle_bytes':len(expected)})
    report={'stock_frames':len(cases),'guarded_outputs':2*len(cases),'mismatches':0,'cases':cases}
    a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(len(cases),'packed nearest-color frames match stock at both strides.')


if __name__=='__main__':main()
