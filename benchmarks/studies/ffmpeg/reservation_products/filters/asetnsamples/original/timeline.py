"""Run the original timeline failures and the repaired native/checked filters through actual FFTools."""
import argparse
import json
from pathlib import Path
import resource
import shlex
import shutil
import subprocess

TOOLS='-resource-dir=/tmp/vive-dvdvideo-format-f89/deps/clang-rt18/sysroot/usr/lib/llvm-18/lib/clang/18'
ASAN=[TOOLS,'-isystem','/usr/lib/llvm-18/lib/clang/18/include','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
EXPRESSIONS=('1','0','gte(n,1)','gte(n,2)','gte(t,0.10)','not(mod(n,2))','between(n,2,9)')

def member(cfg,unit,src,out,flags):
    cmd=subprocess.check_output(['make','-snW','src/'+unit+'.c','V=1',unit+'.o'],cwd=cfg,text=True)
    args=shlex.split(next(l for l in cmd.splitlines() if ' -c ' in l and unit+'.c' in l))
    args[1:1]=[*ASAN,*flags,'-I'+str(cfg/'src'/Path(unit).parent)]
    args[args.index('src/'+unit+'.c')]=str(src)
    args[args.index('-o')+1]=str(out)
    args[args.index('-MF')+1]=str(out.with_suffix('.d'))
    subprocess.run(args,cwd=cfg,check=True)

def compile_one(issuer,regional,role,out):
    cfg=issuer/'builtin/stock'
    out.mkdir(parents=True)
    local=[] if role!='checked' else ['-DCONFIG_LIBVIVE_ASETNSAMPLES=1','-I'+str(regional/'checked/provider/include')]
    source=cfg/'src/libavfilter/af_asetnsamples.c' if role=='upstream' else regional/role/'upstream/libavfilter/af_asetnsamples.c'
    if role=='stock':local+=['-DCONFIG_LIBVIVE_ASETNSAMPLES=0']
    af=out/'af_asetnsamples.o'
    member(cfg,'libavfilter/af_asetnsamples',source,af,local)
    samples=out/'samplefmt.o'
    member(cfg,'libavutil/samplefmt',cfg/'src/libavutil/samplefmt.c',samples,[])
    libs={}
    for name,obj in [('avfilter',af),('avutil',samples)]:
        archive=out/('lib'+name+'.a')
        shutil.copyfile(cfg/('lib'+name)/archive.name,archive)
        subprocess.run(['ar','rcs',archive,obj],check=True)
        libs[name]=archive
    args=list(json.loads((issuer/'program-link-recipes.json').read_text())['links']['stock']['ffmpeg'][0])
    args[args.index('ffmpeg_g')]=str(out/'ffmpeg')
    args[args.index('-lavfilter')]=str(libs['avfilter'])
    args[args.index('-lavutil')]=str(libs['avutil'])
    if role=='checked':
        i=args.index(str(libs['avfilter']))
        args.insert(i+1,str(regional/'checked/provider/libvive_asetnsamples.a'))
    args[1:1]=ASAN
    subprocess.run(args,cwd=cfg,check=True)
    return out/'ffmpeg'

def run(issuer,regional,film,out):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    bare=issuer/'builtin/stock/ffmpeg'
    reports={}
    refs={}
    for role in ('upstream','stock','checked'):
        for mode in ('normal','fatal'):
            arm=out/(role+'-'+mode);arm.mkdir(parents=True)
            if mode=='fatal':program=compile_one(issuer,regional,role,arm/'build')
            else:program=bare if role=='upstream' else regional/role/'ffmpeg'
            records={}
            for exp in EXPRESSIONS:
                for route in ('file','pipe'):
                    name=exp+'-'+route
                    args=[program,'-nostdin','-v','error','-filter_threads','1','-threads','1','-i',film if route=='file' else 'pipe:0',
                          '-map','0:a:0','-af',"asetnsamples=n=17:p=1:enable='"+exp+"'",'-threads','1','-c:a','pcm_s16le','-f','s16le','-']
                    run=subprocess.run(args,input=film.read_bytes() if route=='pipe' else None,capture_output=True,timeout=120)
                    (arm/(name+'.log')).write_bytes(run.stderr)
                    (arm/(name+'.pcm')).write_bytes(run.stdout)
                    if role=='stock' and mode=='normal':refs[name]=run.stdout
                    if role!='upstream':
                        assert run.returncode==0 and run.stdout==refs[name],(role,mode,name,run.returncode)
                    if role=='stock' and mode=='normal' and exp in ('0','1'):
                        assert run.stdout==(out/'upstream-normal'/(name+'.pcm')).read_bytes()
                    diagnostic=[l.strip() for l in run.stderr.decode(errors='replace').splitlines() if 'ERROR: AddressSanitizer:' in l or 'runtime error:' in l or 'SUMMARY: AddressSanitizer:' in l]
                    records[name]={'return':run.returncode,'bytes':len(run.stdout),'diagnostic':diagnostic[:3]}
            id=subprocess.check_output(['readelf','-n',program],text=True).split('Build ID: ')[1].split()[0]
            reports[role+'-'+mode]={'program':id,'movies':records}
            (out/'result.json').write_text(json.dumps(reports,indent=2)+'\n')
            print(issuer.name,role,mode,sum(r['return']!=0 for r in records.values()),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('issuer','regional','film','out'):p.add_argument(n,type=Path)
    run(**vars(p.parse_args()))
