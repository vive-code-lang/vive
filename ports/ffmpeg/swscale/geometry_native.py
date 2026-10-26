"""Check real aligned AVFrames, sanitized Vive output and every allocation refusal."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from check import CACHE, FORMATS, pixels
from geometry_check import FILTERS, admitted, resize_stock
sys.path.insert(0,str(HERE.parent/'upstream'))
from avclient import client_link


def build_caller(cc,build,work,sanitize,control=None,candidate=HERE):
    units=[]
    exports=[(candidate/'resize.vive','sws_resize','vive_sws_resize'),(candidate/'image.vive','sws_row_bytes','vive_sws_row_bytes')]
    if control:exports.append((control/'resize.vive','sws_resize','vive_sws_original'))
    for source,name,symbol in exports:
        unit=work/(symbol+'.c'); units.append(unit)
        with unit.open('wb') as sink:
            subprocess.run([cc,'export',source,name,symbol],stdout=sink,check=True)
    hook=work/'hooks.h'
    hook.write_text('#include <stddef.h>\nvoid *geometry_calloc(size_t,size_t);\nvoid geometry_free(void *);\n'
                    '#define VV_CALLOC geometry_calloc\n#define VV_FREE geometry_free\n')
    cmd=client_link(build)
    pos=cmd.index('ffprobe_g')
    exe=work/'geometry'
    flags=['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer','-include',hook] if sanitize else ['-O3']
    if control:flags.append('-DGEOMETRY_COMPARE')
    cmd[pos:pos+1]=[exe,'-std=c11',*flags,'-I',HERE,'-I',cc.parents[3]/'runtime','-I',build,
                    '-I',(build/'src').resolve(),HERE/'geometry_native.c',*units]
    subprocess.run(cmd,cwd=build,check=True)
    return exe


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c',type=Path,default=CACHE/'png-samples-fc5d5d53/core/.lake/build/bin/nativeC')
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--report',type=Path)
    a=p.parse_args()
    cc,build=a.native_c.resolve(),a.stock_build.resolve()
    results=[]
    with TemporaryDirectory(prefix='vive-geometry-asan-') as temp:
        work=Path(temp)
        exe=build_caller(cc,build,work,True)
        for dims in [(9,7,16,11),(32,18,8,7),(13,11,13,11)]:
            sw,sh,_,_=dims
            for fmt in range(len(FORMATS)):
                data=pixels(fmt,sw,sh,False)
                (work/'source').write_bytes(data)
                for mode,name in enumerate(FILTERS):
                    if not admitted(fmt,mode,dims):continue
                    (work/'oracle').write_bytes(resize_stock(build/'ffmpeg',data,fmt,dims,name))
                    rc=subprocess.run([exe,str(fmt),str(mode),*map(str,dims),work/'source',work/'oracle'],capture_output=True,text=True)
                    if rc.returncode: raise RuntimeError((FORMATS[fmt],name,dims,rc.stderr))
                    results.append({'format':FORMATS[fmt],'filter':name,'geometry':dims,'refused_allocations':int(rc.stdout)})
    receipt={'compiler_archive':cc.parents[4].name,'stock':subprocess.check_output([build/'ffmpeg','-version'],text=True).splitlines()[0],
             'sanitizers':['address','undefined'],'sanitized':'generated Vive C and C caller; stock libraries prebuilt',
             'real_avframes':len(results),'checked_allocation_refusals':sum(r['refused_allocations'] for r in results),'cases':results}
    if a.report:a.report.write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt['real_avframes'],'direct stock/checked AVFrames match; all',receipt['checked_allocation_refusals'],'allocation refusals preserve buffers and free live owners.')


if __name__=='__main__':
    main()
