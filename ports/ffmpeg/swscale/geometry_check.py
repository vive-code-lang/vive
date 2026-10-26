"""Compare checked resizing with FFmpeg's scale filter at the same input and output format."""
import argparse
import ctypes as ct
import json
import random
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import BYTE, CACHE, FORMATS, HERE, POINTER, WORD, pixels, row_bytes

FILTERS = ('neighbor', 'bilinear', 'bicubic')
SEED = 225179

def random_geometries():
    rng = random.Random(SEED)
    return [(rng.randint(4,79),rng.randint(2,51),rng.randint(1,82),rng.randint(1,47)) for _ in range(20)]

GEOMETRIES = [(1,1,3,5), (2,3,1,5), (3,2,8,5), (4,1,9,1), (9,1,4,1), (9,7,13,11),
              (13,11,6,5), (32,18,15,7), (15,7,32,18), (31,29,31,13), (127,63,190,85),
              (128,65,65,47), (129,67,55,39), (129,67,131,69), (512,17,1024,9),
              (53,45,7,6), (64,64,8,8), (33,19,1,1), (127,1,137,1), (8191,1,8192,1),
              (200,135,8,8), (257,129,16,8), (32,23,24,17), (31,25,16,19)]


def resize_stock(ff, src, fmt, dims, filter_name):
    sw,sh,dw,dh=dims
    return subprocess.check_output([ff,'-nostdin','-v','error','-filter_threads','1',
        '-f','rawvideo','-pixel_format',FORMATS[fmt],'-video_size',f'{sw}x{sh}','-i','pipe:0',
        '-frames:v','1','-vf',f'scale={dw}:{dh}'+(f':flags={filter_name}' if filter_name else ''),'-pix_fmt',FORMATS[fmt],
        '-threads:v','1','-f','rawvideo','pipe:1'],input=src)


def compile_resize(compiler, work):
    code=work/'resize.c'
    with code.open('wb') as sink:
        subprocess.run([compiler,'export',HERE/'resize.vive','sws_resize','vive_sws_resize'],stdout=sink,check=True)
    lib=work/'resize.so'
    subprocess.run(['cc','-O3','-fPIC','-shared','-I',compiler.parents[3]/'runtime',code,'-o',lib],check=True)
    fn=ct.CDLL(str(lib)).vive_sws_resize
    fn.argtypes=[POINTER,ct.c_size_t,POINTER,ct.c_size_t,*([WORD]*8),ct.POINTER(WORD)]
    fn.restype=ct.c_bool
    return fn


def compare(fn, f, mode, dims, source, oracle, padded):
    sw,sh,dw,dh=dims
    sb,db=row_bytes(f,sw),row_bytes(f,dw)
    ss,ds=(sb+5,db+11) if padded else (sb,db)
    ns,nd=ss*(sh-1)+sb,ds*(dh-1)+db
    src=(BYTE*(ns+14))(*([229]*(ns+14)))
    dst=(BYTE*(nd+18))(*([227]*(nd+18)))
    want=bytearray(dst)
    for y in range(sh):
        src[3+y*ss:3+y*ss+sb]=source[y*sb:(y+1)*sb]
    for y in range(dh):
        want[5+y*ds:5+y*ds+db]=oracle[y*db:(y+1)*db]
    keep=bytes(src)
    n=WORD(91)
    ok=fn(ct.cast(ct.byref(src,3),POINTER),ns,ct.cast(ct.byref(dst,5),POINTER),nd,
          f,mode,sw,sh,dw,dh,ss,ds,ct.byref(n))
    actual=bytes(dst)
    if not ok or n.value!=nd or bytes(src)!=keep or actual!=want:
        bad=next((i for i,(a,b) in enumerate(zip(actual,want)) if a!=b),None)
        raise AssertionError((FORMATS[f],FILTERS[mode],dims,padded,ok,n.value,bad,None if bad is None else (actual[bad],want[bad])))


def admitted(fmt,mode,dims):
    sw,sh,dw,dh=dims
    if (sw,sh)==(dw,dh): return True
    if mode!=0:
        factor=2 if mode==1 else 4
        def active(a,b):
            size=max(1,min(a-2,1+max(factor,(factor*a+b-1)//b)))
            return (size+3)//4*4<256
        return active(sw,dw) and active(sh,dh) and (fmt>1 or dw%8==0)
    return 0<=fmt<len(FORMATS)


def refusals(fn):
    src=(BYTE*1024)(*([173]*1024))
    dst=(BYTE*1024)(*([227]*1024))
    cases={'unknown_filter':(2,5,12,8,7,6,12,7),
           'unknown_format':(9,0,12,8,7,6,12,7),
           'invalid_stride':(2,0,12,8,7,6,11,7),
           'overflowing_stride':(2,0,12,8,7,6,2**64-1,7),
           'zero_dimension':(2,0,12,8,7,0,12,7),
           'partial_mono_filter':(0,2,24,8,7,4,3,1),
           'unqualified_cascade':(2,2,512,1,4,1,512,4)}
    for key,args in cases.items():
        out=WORD(91)
        assert not fn(src,1024,dst,1024,*args,ct.byref(out)) and out.value==91 and bytes(dst)==bytes([227])*1024,key
    return list(cases)


def edge_pixels(fmt,w,h):
    if fmt<2:
        return bytes(0xa5 if (x+y)%3 else 0x5a for y in range(h) for x in range(row_bytes(fmt,w)))
    n=(1,1,3,3,4,2,2)[fmt-2]
    wide=fmt in (3,5,8)
    out=bytearray()
    levels=(0,65535,1,65534,32768,65280,255,256)
    for y in range(h):
        for x in range(w):
            for c in range(n):
                v=levels[((x//3)*(c+1)+y//2+3*c)%len(levels)]
                out.extend(v.to_bytes(2,'big') if wide else bytes((v&255,)))
    return bytes(out)


def all_point_colors(fn,ff):
    # Each 256×256 frame contains every G/B pair for one R. Changing only
    # height takes FFmpeg's real full-chroma scaling path on every RGB value.
    w=256; h=256; dh=257; colors=65536
    green=b''.join(bytes([g])*256 for g in range(256))
    blue=bytes(range(256))*256
    recorded={}
    for fmt in (4,6):
        size=3 if fmt==4 else 4
        alpha=bytes((g*7+b*53)&255 for g in range(256) for b in range(256))
        raw_size=w*h*size
        out_size=w*dh*size
        for start in range(0,256,8):
            batch=bytearray(raw_size*8)
            for r in range(start,start+8):
                frame=bytearray(raw_size)
                frame[0::size]=bytes([r])*colors
                frame[1::size]=green;frame[2::size]=blue
                if size==4:frame[3::size]=alpha
                at=(r-start)*raw_size
                batch[at:at+raw_size]=frame
            oracle=subprocess.check_output([ff,'-v','error','-nostdin','-filter_threads','1','-f','rawvideo',
                '-pixel_format',FORMATS[fmt],'-video_size','256x256','-i','pipe:0','-frames:v','8',
                '-vf','scale=256:257:flags=neighbor','-pix_fmt',FORMATS[fmt],'-threads:v','1','-f','rawvideo','pipe:1'],input=batch)
            assert len(oracle)==out_size*8
            readonly=(BYTE*len(batch)).from_buffer(batch)
            for k in range(8):
                out=(BYTE*out_size)();written=WORD(0)
                ok=fn(ct.cast(ct.byref(readonly,k*raw_size),POINTER),raw_size,out,out_size,fmt,0,w,h,w,dh,
                      w*size,w*size,ct.byref(written))
                assert ok and written.value==out_size and bytes(out)==oracle[k*out_size:(k+1)*out_size],(fmt,start+k)
        recorded[FORMATS[fmt]]={'distinct_rgb_colors':256**3,'oracle_frames':256,'oracle_active_bytes':256*out_size}
    return recorded

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock/ffmpeg')
    p.add_argument('--report',type=Path)
    p.add_argument('--exhaustive-point',action='store_true',help='compare every 24-bit RGB value and all alpha values to the stock scaler')
    a=p.parse_args()
    counts={}
    amount=0
    measures={}
    samples=[(d,False) for d in [*GEOMETRIES,*random_geometries(),(13,11,13,11)]]
    samples.extend((d,True) for d in [(9,7,16,11),(31,29,16,13),(53,45,7,6),(65,33,39,21)])
    with TemporaryDirectory(prefix='vive-pixel-geometry-') as temp:
        fn=compile_resize(a.native_c.resolve(),Path(temp))
        for dims,edges in samples:
            sw,sh,_,_=dims
            for f in range(len(FORMATS)):
                src=edge_pixels(f,sw,sh) if edges else pixels(f,sw,sh,False)
                for mode,name in enumerate(FILTERS):
                    if not admitted(f,mode,dims): continue
                    expected=resize_stock(a.stock,src,f,dims,name)
                    if name=='bicubic': assert expected==resize_stock(a.stock,src,f,dims,None)
                    for padded in (False,True): compare(fn,f,mode,dims,src,expected,padded)
                    counts[name]=1+counts.get(name,0)
                    amount+=len(expected)
                    by=measures.setdefault(FORMATS[f],{})
                    by[name]=1+by.get(name,0)
        rejected=refusals(fn)
        exhaustive=all_point_colors(fn,a.stock) if a.exhaustive_point else {}
    data={'stock':subprocess.check_output([a.stock,'-version'],text=True).splitlines()[0],
          'input_output_format':'same packed format, default color/range', 'compiler_archive':a.native_c.resolve().parents[4].name,
          'geometry_and_edge_pattern':samples,'random_geometry_seed':SEED,'oracle_frames_by_filter':counts,'by_format':measures,
          'checked_runs':2*sum(counts.values()),'oracle_active_bytes':amount,'all_color_point':exhaustive,'mismatches':0,'guarded_refusals':rejected}
    if a.report: a.report.write_text(json.dumps(data,indent=2)+'\n')
    print(counts, 'stock frames,',data['checked_runs'],'checked tight/padded outputs')


if __name__=='__main__':
    main()
