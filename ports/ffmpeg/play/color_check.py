"""Exercise real player refusal and linked display-route identity on checked-color builds."""
from pathlib import Path
import re
import sys
import platform
import subprocess
from check import HERE, clean, shim_env
from video_check import y4m


def checked_color(args,work):
    unit=args.vive.parent/'play_video_pixels.c'
    symbols=subprocess.check_output(['nm',str(args.vive)],text=True)
    assert re.search(r'\b_?vive_play_video_pixels$',symbols,re.M) and not re.search(r'\b_?sws_scale_frame$',symbols,re.M)
    if sys.platform=='darwin':
        lines=subprocess.check_output(['otool','-L',args.vive],text=True).splitlines()[1:]
        dependencies=[line.strip().split(' (')[0].split('/')[-1] for line in lines]
    else:
        lines=subprocess.check_output(['ldd',args.vive],text=True).splitlines()
        dependencies=[line.strip().split()[0].split('/')[-1] for line in lines if line.strip()]
    assert not any('avutil' in name or 'swscale' in name for name in dependencies)
    hdr=work/'planar-fault.h';code=work/'planar-fault.c';obj=work/'planar-fault.o';exe=work/'vive-ffplay-fault'
    hdr.write_text('#include <stddef.h>\nvoid *test_calloc(size_t,size_t);\nvoid test_free(void *);\n'
                   '#define VV_CALLOC test_calloc\n#define VV_FREE test_free\n')
    code.write_text('''#include <stdio.h>
#include <stdlib.h>
static unsigned attempts, live;
void *test_calloc(size_t n,size_t size) {
    ++attempts;
    if(attempts==strtoul(getenv("PLAY_FAIL_ALLOC"),NULL,10)) return NULL;
    void *p=calloc(n,size); if(p) ++live;return p;
}
void test_free(void *p) { if(p) --live;free(p); }
__attribute__((destructor)) static void receipt(void) {
    fprintf(stderr,"planar-alloc %u %u\\n",attempts,live);
}
''')
    flags=['-std=c11','-O1' if args.sanitize else '-O2','-I',str(HERE.parents[2]/'core/runtime')]
    if args.sanitize:flags+=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
    subprocess.run([args.cc,*flags,'-include',hdr,'-c',unit,'-o',obj],check=True)
    other=sorted(p for p in args.vive.parent.glob('*.o') if p.stem!='play_video_pixels')
    subprocess.run([args.cc,*flags,'-DVIVE_PLAY_VIDEO','-DVIVE_PLAY_CHECKED_COLOR','-I',args.sdl_prefix/'include/SDL2',
            *[HERE/s for s in ('player.c','source.c','pull.c','device.c','video.c','color_checked.c')],HERE.parent/'flac_stream.c',
            code,obj,*other,'-L',args.sdl_prefix/'lib','-lSDL2','-Wl,-rpath,'+str(args.sdl_prefix/'lib'),
            '-pthread','-lm','-o',exe],check=True)
    logs=[]
    def observe(fail):
        d=work/('rgb-fault-'+str(fail));env=shim_env(args.sdl_prefix,args.shim,d);env['PLAY_FAIL_ALLOC']=str(fail)
        for ext in ('.rgb','.tsv'):Path(str(d)+ext).unlink(missing_ok=True)
        proc=subprocess.run([exe,'-autoexit','-an','-nostats','-v','error','-f','yuv4mpegpipe',src],
                            env=env,capture_output=True,timeout=6);clean(proc.stderr)
        match=re.search(rb'planar-alloc (\d+) (\d+)',proc.stderr);assert match and int(match[2])==0
        rgb=Path(str(d)+'.rgb');data=rgb.read_bytes() if rgb.exists() else b''
        logs.append(dict(denial=fail,status=proc.returncode,attempts=int(match[1]),live=int(match[2]),texture_bytes=len(data)))
        return proc.returncode,int(match[1]),data
    src=work/'checked-fault.y4m';wire,_,_=y4m(17,13,24,1,2,True,False,'mpeg2');src.write_bytes(wire)
    status,total,original=observe(0);assert status==0 and total>0 and total%2==0 and len(original)==17*13*3*2
    per_frame=total//2
    for fail in range(1,total+1):
        status,attempts,data=observe(fail)
        assert status!=0 and attempts==fail and data==original[:((fail-1)//per_frame)*17*13*3],(fail,status,attempts,len(data))
    return dict(dispatch=platform.machine()+' YUV420P to SDL BGR888',executable_bytes=args.vive.stat().st_size,
                linked_SDL_dependencies=dependencies,
                checked_conversion_symbol=True,native_swscale_symbol=False,owner_refusals=logs)
