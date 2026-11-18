"""Compare registered long-block callbacks, every caller buffer, and native FP flags."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command
from ports.ffmpeg.mpaudio.float.build import install_window_order
from ports.ffmpeg.mpaudio.imdct_blocks.build import objects


def qualify(a):
    b,w=a.stock.resolve(),a.work.resolve()
    w.mkdir(exist_ok=True,parents=True)
    src=(b/'src').resolve()
    units=objects(w,a.native,a.cc,a.runtime,emitted=a.emitted)
    inc=w/'include'
    install_window_order(inc,a.cc)
    isa_x86='#define ARCH_X86 1' in (b/'config.h').read_text()
    selected=['libavcodec/mpegaudiodsp_fixed.c','libavcodec/mpegaudiodsp_float.c']
    if isa_x86:selected.append('libavcodec/x86/mpegaudiodsp.c')
    template='libavcodec/mpegaudiodsp_template.c'
    for unit in set(selected+[template,'libavcodec/x86/mpegaudiodsp.c']):
        dest=w/unit;dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes((src/unit).read_bytes())
    subprocess.run(['git','apply','--include='+template,'--include=libavcodec/x86/mpegaudiodsp.c',
                    a.patch.resolve()],cwd=w,check=True)
    # The stock headers do not include the checked provider's assertion header.
    for unit in selected:
        cmd,orig=compile_command(b,unit)
        obj=w/(unit.replace('/','_')+'.o')
        cmd[cmd.index(orig)],cmd[cmd.index('-o')+1]=w/unit,obj
        if '-MF' in cmd:cmd[cmd.index('-MF')+1]=obj.with_suffix('.d')
        cmd[1:1]=['-include',str(src/'libavutil/avassert.h'),'-I'+str(inc),'-I'+str(src/'libavcodec'),
                  '-I'+str(src/Path(unit).parent),'-DCONFIG_LIBVIVE_MPAUDIO=1']
        subprocess.run(cmd,cwd=b,check=True)
        units.append(obj)
    conf=dict(line.split('=',1) for line in (b/'ffbuild/config.mak').read_text().splitlines()
              if line.startswith('EXTRALIBS-'))
    libs=[b/f'lib{x}/lib{x}.a' for x in ('avcodec','avutil')]
    flags=[y for x in ('avcodec','avutil') for y in shlex.split(conf['EXTRALIBS-'+x])]
    bins=[]
    for name,extra in (('stock',[]),('checked',units)):
        exe=w/name
        subprocess.run([a.cc,'-O2','-std=c11','-fno-strict-aliasing','-frounding-math','-I',b,'-I',src,
                        HERE/'probe.c',*extra,*libs,*flags,'-o',exe],check=True)
        bins.append(exe)
    profiles=[0,0x10,0x40,0x80,0x4000,-1] if isa_x86 else [0,-1]
    total=0
    for cpu in profiles:
        ref,got=[subprocess.check_output([exe,str(cpu)]) for exe in bins]
        if got != ref:
            diff=next((i for i,(x,y) in enumerate(zip(ref,got)) if x!=y),None)
            # 32-byte tail alignment makes each struct 7,008 bytes. A signed status word precedes it.
            span=4+584*3*4
            row,pos=divmod(diff,span)
            raise AssertionError((cpu,len(ref),len(got),row,pos,ref[diff:diff+8].hex(),got[diff:diff+8].hex()))
        total+=len(ref)
    print(f'{len(profiles)} callback selections: {total} bytes identical in inputs, overlap, all outputs and FP flags')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('stock','work','patch'):p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--cc',default='clang')
    p.add_argument('--emitted',type=Path)
    p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--native',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    qualify(p.parse_args())
