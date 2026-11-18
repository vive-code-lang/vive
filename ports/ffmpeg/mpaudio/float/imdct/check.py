"""Compare the registered float IMDCT's spectral, history and output planes with stock FFmpeg."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.float.build import scalar_order
from ports.ffmpeg.mpaudio.spectral_check import between
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command


def oracle(src):
    decoder = (src / 'libavcodec/mpegaudiodec_template.c').read_text()
    floating = (src / 'libavcodec/mpegaudiodec_float.c').read_text()
    return '\n'.join((
        '#include "libavcodec/mpegaudiodsp.h"\n#include <string.h>',
        '#define INTFLOAT float\n#define SUINTFLOAT float\n#define SBLIMIT 32',
        between(floating, '#define SHR(a,b)', '#define OUT_FMT'),
        between(decoder, '#define C3 FIXHR', 'static int handle_crc'),
        'typedef struct { int block_type, switch_point; _Alignas(32) float sb_hybrid[576]; } GranuleDef;',
        'typedef struct { MPADSPContext mpadsp; } MPADecodeContext;',
        between(decoder, 'static void compute_imdct', '/* main layer3 decoding function */'),
        '''void reference_granule(MPADSPContext *dsp, float *hybrid, float *history, float *out,
                                  unsigned block, unsigned mixed)
{
    MPADecodeContext s = { .mpadsp = *dsp };
    GranuleDef g = { .block_type = block, .switch_point = mixed };
    memcpy(g.sb_hybrid,hybrid,sizeof(g.sb_hybrid));
    compute_imdct(&s,&g,out,history);
    memcpy(hybrid,g.sb_hybrid,sizeof(g.sb_hybrid));
}'''))


def grade(args, work):
    build = args.stock.resolve()
    src = (build / 'src').resolve()
    cc = args.cc
    generated = args.emitted or work / 'imdct.c'
    if not args.emitted:
        with generated.open('wb') as out:
            subprocess.run([args.native, 'export', HERE/'granule.vive', 'mp3_imdct_float',
                            'vive_mp3_imdct_float'], stdout=out, check=True)
    original = work / 'oracle.c'
    original.write_text(oracle(src))
    flags = ['-std=c11','-O2','-fno-fast-math','-frounding-math','-ffp-contract=off']
    san = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitize else []
    obj = work / 'checked.o'
    subprocess.run([cc,*flags,*san,'-I',args.runtime,'-c',generated,'-o',obj],check=True)
    includes = ['-I',build,'-I',src]
    opts = tuple(args.scalar_flags)
    ref_obj = work / 'reference.o'
    subprocess.run([cc,'-std=c11','-O3','-fno-signed-zeros',*opts,*includes,
                    '-c',original,'-o',ref_obj],check=True)
    objects = [ref_obj,obj]
    if opts:
        target = 'libavcodec/mpegaudiodsp_float.c'
        command,_ = compile_command(build,target)
        command[command.index('-o')+1] = work / 'scalar.o'
        if '-MF' in command: command[command.index('-MF')+1] = work / 'scalar.d'
        subprocess.run([*command,*opts],cwd=build,check=True)
        objects.append(work/'scalar.o')
    config = (build/'ffbuild/config.mak').read_text().splitlines()
    flags_by_lib = dict(line.split('=',1) for line in config if line.startswith('EXTRALIBS-'))
    libs = [build/f'lib{name}/lib{name}.a' for name in ('avcodec','avutil')]
    for name in ('avcodec','avutil'):
        libs.extend(shlex.split(flags_by_lib.get('EXTRALIBS-'+name,'')))
    exe = work / 'probe'
    subprocess.run([cc,*flags,*san,*includes,HERE/'probe.c',*objects,*libs,'-o',exe],check=True)
    fused, _ = scalar_order(cc,opts,())
    subprocess.run([exe,str(fused),*([str(args.cpu)] if args.cpu is not None else [])],check=True)
    if args.ambient:
        host = args.host_emitted or work/'imdct-host.c'
        if not args.host_emitted:
            with host.open('wb') as out:
                port = HERE.parent
                subprocess.run([args.native,'export',HERE/'granule.vive','mp3_imdct_host','vive_mp3_imdct_host',
                                '--use-module',port/'arithmetic.vive',port/'host_arithmetic.vive',
                                '--trust-foreign-module',port/'host_arithmetic.vive','--trust-foreign-module',
                                ROOT/'core/std/ambient_f32.vive'],stdout=out,check=True)
        host_obj = work/'host.o'
        subprocess.run([cc,*flags,*san,'-I',args.runtime,'-c',host,'-o',host_obj],check=True)
        ambient = work/'ambient-probe'
        direct = [host_obj,*objects]
        profile = []
        if args.order_object:
            profile = ['-DVIVE_TEST_IMDCT_ORDER=1']
            direct.append(args.order_object.resolve())
        subprocess.run([cc,*flags,*san,*includes,*profile,HERE/'ambient_probe.c',*direct,
                        *libs,'-o',ambient],check=True)
        subprocess.run([ambient,str(fused)],check=True)
        if args.samples:
            from ports.ffmpeg.mpaudio.float.imdct.ambient_registered import run
            stock_fused, _ = scalar_order(cc,tuple(shlex.split(os.environ.get('CFLAGS',''))),())
            print(run(build,work/'ambient-media',obj,host_obj,args.samples.resolve(),stock_fused,san,
                      args.order_object.resolve() if args.order_object else None))
    if args.samples:
        from ports.ffmpeg.mpaudio.float.imdct.registered import run
        stock_fused, _ = scalar_order(cc,tuple(shlex.split(os.environ.get('CFLAGS', ''))),())
        print(run(build,work,obj,args.samples.resolve(),stock_fused,san))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock',type=Path,required=True)
    parser.add_argument('--native',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    parser.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    parser.add_argument('--emitted',type=Path,help='compile an export produced on another host')
    parser.add_argument('--work',type=Path)
    parser.add_argument('--cc',default=os.environ.get('CC','cc'))
    parser.add_argument('--scalar-flags',action='append',default=[],help='additional C compiler option for the direct scalar oracle')
    parser.add_argument('--sanitize',action='store_true')
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--ambient',action='store_true',help='compare directed and subnormal arithmetic and sticky flags')
    parser.add_argument('--order-object',type=Path,help='registered x86 object containing the callback classifier')
    parser.add_argument('--host-emitted',type=Path,help='ambient export produced on another host')
    parser.add_argument('--samples',type=Path,help='compare every observed granule and decoded PCM against stock')
    args = parser.parse_args()
    if args.work:
        args.work.mkdir(exist_ok=True,parents=True)
        grade(args,args.work.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            grade(args,Path(tmp))
