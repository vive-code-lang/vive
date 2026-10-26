"""Grade the public plane ABI, real registered callback/refusals and pristine stock exception."""
import argparse
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'upstream'))
from y4m_build import ffmpeg_link
from avclient import client_link


def execute(cmd, **kwargs):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs).stdout


def export(native, source, dest, symbol):
    dest.write_bytes(execute([native,'export',source,'transpose_slice',symbol]))


def relink(build, exe, objs, flags):
    args=ffmpeg_link(build)
    out=args.index('ffmpeg_g')
    args[out:out+1]=[str(exe),*flags,*map(str,objs)]
    execute(args,cwd=build)


def raw(exe, fmt, w, h, frame, control=None):
    args=[exe,'-v','error','-noauto_conversion_filters','-f','rawvideo','-pixel_format',fmt,
          '-video_size',f'{w}x{h}','-i','pipe:0','-filter_threads','4','-vf','transpose=clock',
          '-frames:v','1','-pix_fmt',fmt,'-c:v','rawvideo','-threads:v','1','-f','rawvideo','pipe:1']
    # Limit the two isolated stock probes to their child process, without core files.
    def no_core(): resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    env=dict(os.environ)
    if control: env['VIVE_TRANSPOSE_CONTROL']=control
    return subprocess.run(args,input=frame,capture_output=True,env=env,preexec_fn=no_core)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('work','stock','candidate','native-c','runtime'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--cc',default=os.environ.get('CC','cc'))
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--stock-unsupported',action='store_true',help='run two known-fault stock probes as isolated children')
    p.add_argument('--report',type=Path)
    a=p.parse_args(); work=a.work.resolve(); work.mkdir(parents=True,exist_ok=True)
    native=a.native_c.resolve(); runtime=a.runtime.resolve(); stock=a.stock.resolve(); candidate=a.candidate.resolve()
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if a.sanitize else []
    source=HERE/'transpose.vive'; production=work/'production.c'
    export(native,source,production,'vive_transpose_slice')
    if production.read_bytes()!=(candidate.parent/'link/transpose.c').read_bytes():
        raise ValueError('generated plane differs from registered archive input')
    cc=[a.cc,'-std=c11','-O3','-fPIC','-I',str(HERE),'-I',str(runtime),*flags]
    direct=work/'guard'
    execute([*cc,HERE/'guard.c',production,'-o',direct]); grade=json.loads(execute([direct]))
    frame_grade=work/'frame-guard'
    api=client_link(candidate); at=api.index('ffprobe_g')
    api[at:at+1]=[str(frame_grade),'-std=c11','-O2',*flags,'-I',str(HERE),'-I',str(runtime),
                  '-I',str(candidate),'-I',str((candidate/'src').resolve()),str(HERE/'frame_guard.c'),str(production)]
    execute(api,cwd=candidate); spans=json.loads(execute([frame_grade]))
    real=work/'actual.o'; hook=work/'controls.o'; client=work/'ffmpeg-controls'
    execute([*cc,'-Dvive_transpose_slice=vive_transpose_actual','-c',production,'-o',real]);
    execute([*cc,'-c',HERE/'controls.c','-o',hook]); relink(candidate,client,[hook,real],flags)
    w,h=17,19
    picture=bytes((i*31+7)&255 for i in range(w*h))
    expected=bytes(picture[(h-1-x)*w+y] for y in range(w) for x in range(h))
    for exe in (stock/'ffmpeg',candidate/'ffmpeg',client):
        r=raw(exe,'gray',w,h,picture)
        if r.returncode or r.stdout!=expected: raise AssertionError((exe,r.returncode,r.stderr))
    refusals={}
    for mode in ('refuse','short-view','short-count'):
        r=raw(client,'gray',w,h,picture,mode)
        if r.returncode==0 or r.stdout or r.stderr.count(f'controlled slice [4,8) {mode}'.encode())!=1:
            raise AssertionError((mode,r.returncode,len(r.stdout),r.stderr))
        if b'Sanitizer' in r.stderr or b'runtime error:' in r.stderr: raise AssertionError(r.stderr)
        refusals[mode]={'returncode':r.returncode,'output_bytes':len(r.stdout),'selected_job':[4,8]}
    # Change only the checked 8-bit pixel. The release filter object is unchanged.
    old='  bytes.load value src from ?\n  bytes.store dst to value ?'
    new='  bytes.load value src from ?\n  xor value value 1\n  bytes.store dst to value ?'
    text=source.read_text()
    if text.count(old)!=1: raise ValueError('expected one 8-bit pixel copy')
    changed=work/'changed.vive'; changed.write_text(text.replace(old,new))
    mutant=work/'ffmpeg-changed'; mc=work/'changed.c'; mo=work/'changed.o'
    export(native,changed,mc,'vive_transpose_slice');execute([*cc,'-c',mc,'-o',mo]);relink(candidate,mutant,[mo],flags)
    r=raw(mutant,'gray',w,h,picture)
    if r.returncode or r.stdout!=bytes(x^1 for x in expected): raise AssertionError(('source perturbation',r.stderr))
    stock_faults={}
    if a.stock_unsupported:
        for fmt,unit in (('rgbf32le',12),('rgba128le',16)):
            o=raw(stock/'ffmpeg',fmt,3,2,bytes(range(6*unit)))
            stock_faults[fmt]={'geometry':[3,2],'returncode':o.returncode,'output_bytes':len(o.stdout),
                               'stderr':o.stderr.decode(errors='replace')}
    report={'ffmpeg_revision':'239f2c733de417201d7ad3b3b8b0d9b63285b2b1',
            'host':f'{platform.system()} {platform.release()} {platform.machine()}',
            'compiler':execute([a.cc,'--version']).decode().splitlines()[0],
            'sanitized_generated_code':a.sanitize,'direct':grade,'avframe_adapter':spans,'registered_refusals':refusals,
            'controlled_source_change':{'format':'gray','geometry':[w,h],'direction':'clock',
                                        'threads':4,'changed_pixels':len(expected),'xor_per_pixel':1},
            'stock_unsupported_probes':stock_faults}
    data=json.dumps(report,indent=2)+'\n'
    if a.report: a.report.write_text(data)
    else: print(data,end='')


if __name__=='__main__': main()
