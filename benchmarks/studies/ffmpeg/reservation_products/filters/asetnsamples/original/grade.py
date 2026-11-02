"""Run the checked audio framer on held, short, failing and ordinary FFmpeg inputs."""
import argparse
import gzip
import json
import os
import resource
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PKG=Path('ports/ffmpeg/avfilter/asetnsamples')
TU='libavfilter/af_asetnsamples'
OBSERVE={'ff_get_audio_buffer':'asn_get_audio_buffer','av_frame_copy_props':'asn_copy_props',
         'ff_inlink_consume_samples':'asn_consume_samples','ff_inlink_consume_frame':'asn_consume_frame','ff_filter_frame':'asn_send_frame'}

def replace(text,before,after):
    assert text.count(before)==1,before
    return text.replace(before,after)

def build(repo,issuer,compiler,role,dest):
    cfg=issuer/'builtin/stock'
    dest.mkdir(parents=True)
    work=dest/'upstream'
    for rel in ('configure',TU+'.c'):
        path=work/rel;path.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(cfg/'src'/rel,path)
    for name in ('native-timeline.patch','ffmpeg.patch'):
        subprocess.run(['git','apply',repo/PKG/name],cwd=work,check=True)
    selected=role.startswith('checked')
    key=role.split('-',1)[1] if '-' in role else 'normal'
    project=repo
    source=work/(TU+'.c')
    if key!='normal' and not selected:
        native={'pad':('if (!s->pad || ctx->is_disabled ||','if (1 || ctx->is_disabled ||'),
                'ready':('ff_filter_set_ready(ctx, 100);','(void)ctx;')}
        source.write_text(replace(source.read_text(),*native[key]))
    if key!='normal' and selected:
        project=dest/'project'
        (project/PKG).parent.mkdir(parents=True)
        (project/'core').symlink_to(repo/'core')
        (project/'ports/ffmpeg/avutil').symlink_to(repo/'ports/ffmpeg/avutil')
        (project/'ports/ffmpeg/avfilter/flow').symlink_to(repo/'ports/ffmpeg/avfilter/flow')
        shutil.copytree(repo/PKG,project/PKG)
        src=project/PKG/'asetnsamples.vive'
        pairs={'pad':('padding: eq pad 0 -> direct enabled','padding: eq pad pad -> direct enabled'),
               'ready':('reschedule: call ready job ?','reschedule: jump done')}
        src.write_text(replace(src.read_text(),*pairs[key]))
    flags=['-DCONFIG_LIBVIVE_ASETNSAMPLES='+str(int(selected))]
    lib=[]
    if selected:
        prov=dest/'provider'
        env=os.environ|{'PYTHONPATH':str(project/'ports/ffmpeg')+':'+str(repo/'ports/ffmpeg')}
        subprocess.run([sys.executable,'-S','-c','from avfilter.asetnsamples.build import library; import sys; from pathlib import Path; library(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3],Path(sys.argv[4]))',
                        prov,compiler,'/usr/bin/clang-18',project/'core/runtime'],env=env,check=True)
        flags+=['-I'+str(prov/'include')];lib=[str(prov/'libvive_asetnsamples.a')]
    rec=subprocess.check_output(['make','-snW','src/'+TU+'.c','V=1',TU+'.o'],cwd=cfg,text=True)
    cmd=shlex.split(next(s for s in rec.splitlines() if ' -c ' in s and TU+'.c' in s))
    caller=dest/'af_asetnsamples.o'
    cmd[1:1]=[*flags,'-I'+str(cfg/'src/libavfilter')]
    cmd[cmd.index('src/'+TU+'.c')]=str(source)
    cmd[cmd.index('-o')+1]=str(caller)
    cmd[cmd.index('-MF')+1]=str(dest/'caller.d')
    subprocess.run(cmd,cwd=cfg,check=True)
    real=dest/'libavfilter.a'
    shutil.copyfile(cfg/'libavfilter/libavfilter.a',real)
    subprocess.run(['ar','rcs',real,caller],check=True)
    actor_obj=dest/'actor.o'
    subprocess.run(['/usr/bin/clang-18','-O2','-I',cfg,'-I',cfg/'src','-c',HERE/'actor.c','-o',actor_obj],check=True)
    sub=dest/'observed';sub.mkdir()
    observed=sub/caller.name
    rename=[s for a,b in OBSERVE.items() for s in ('--redefine-sym',a+'='+b)]
    subprocess.run(['objcopy',*rename,caller,observed],check=True)
    series=json.loads((issuer/'program-link-recipes.json').read_text())['links']['stock']
    for name,label in [('ffmpeg','ffmpeg'),('ffprobe','ffprobe'),('actor','ffprobe')]:
        argv=list(series[label][0])
        argv[argv.index(label+'_g')]=str(dest/name)
        i=argv.index('-lavfilter')
        argv[i:i+1]=[str(real),*lib]
        if name=='actor':
            argv=[a for a in argv if not(a.startswith('fftools/') and a.endswith('.o'))]
            argv[1:1]=[str(actor_obj),str(observed)]
        subprocess.run(argv,cwd=cfg,check=True)

def cases():
    normal=[(n,pad,disabled,fmt,ch,count,batch,'none','none',-1)
            for n in (1,4,8,17,31) for pad in (0,1) for disabled in (0,1,2)
            for fmt,ch,count,batch in [('u8',1,0,1),('u8',2,5,2),('s16',2,6,3),('s16p',10,5,5),('fltp',2,8,8)]]
    events=[(5,1,0,'u8p',2,5,3,event,'none',-1) for event in ('demand','cancel','input-error')]
    faults=[(n,1,disable,'s16p',2,5,3,'none',fault,at) for n,disable in ((4,0),(31,0),(4,1))
            for fault in ('alloc','props','send','take','empty') for at in (0,1)]
    timing=[(n,pad,0,'u8p',2,7,3,event,'none',-1) for n in (1,5,17) for pad in (0,1) for event in ('timeline-on','timeline-alternate','shrink','expand','turn-pad-on','turn-pad-off')]
    return normal+events+faults+timing

def graphs(app):
    rows=[]
    for case in cases():
        p=subprocess.run([app,*map(str,case)],capture_output=True,timeout=40)
        lines=p.stdout.decode().splitlines()
        if p.returncode:raise RuntimeError((case,p.returncode,p.stderr[-380:],lines[-5:]))
        assert lines[0]=='config 0',(case,p.stderr,lines[:3])
        ends=next(s.split()[1:] for s in lines if s.startswith('end'))
        assert all(v=='1' for v in ends),(case,ends)
        pads=next(s.split()[1:] for s in lines if s.startswith('pad-end'))
        for i,released in enumerate(pads):
            assert released==('0' if case[-2]=='alloc' and i==case[-1] else '1'),(case,pads,i)
        rows.append([case,lines])
    return rows

def movies(app,film):
    results={}
    for n in (1,257,1024,4093):
        for pad in (0,1):
            for mode in ('file','pipe'):
                cmd=[app,'-nostdin','-v','error','-filter_threads','1','-threads','1','-i',film if mode=='file' else 'pipe:0','-map','0:a:0',
                     '-af',f'asetnsamples=n={n}:p={pad}','-c:a','pcm_s16le','-threads','1','-f','s16le','-']
                results[f'{n}-{pad}-{mode}']=subprocess.check_output(cmd,input=None if mode=='file' else film.read_bytes(),stderr=subprocess.PIPE,timeout=150)
    for expression in ('1','0','gte(n,1)','gte(n,2)','gte(t,0.10)','not(mod(n,2))','between(n,2,9)'):
        for mode in ('file','pipe'):
            cmd=[app,'-nostdin','-v','error','-filter_threads','1','-threads','1','-i',film if mode=='file' else 'pipe:0','-map','0:a:0',
                 '-af',"asetnsamples=n=17:p=1:enable='"+expression+"'",'-threads','1','-c:a','pcm_s16le','-f','s16le','-']
            results['timeline-'+expression+'-'+mode]=subprocess.check_output(cmd,input=None if mode=='file' else film.read_bytes(),stderr=subprocess.PIPE,timeout=150)
    return results

def run(repo,issuer,compiler,film,out):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    original=baseline_movies=None
    reports={}
    for variant in ('normal','pad','ready'):
        pair={}
        for arm in ('stock','checked'):
            role=arm if variant=='normal' else arm+'-'+variant
            dest=out/role
            build(repo,issuer,compiler,role,dest)
            rows=graphs(dest/'actor')
            films=movies(dest/'ffmpeg',film)
            (dest/'graphs.json.gz').write_bytes(gzip.compress(json.dumps(rows).encode(),mtime=0))
            if original is None:original,baseline_movies=rows,films
            if arm=='stock':
                pair['rows'],pair['films']=rows,films
            else:
                assert rows==pair['rows'] and films==pair['films'],role
            changed=[i for i,(a,b) in enumerate(zip(original,rows,strict=True)) if a!=b]
            changed_films=[k for k,v in films.items() if v!=baseline_movies[k]]
            if variant!='normal':assert changed,(variant,role)
            assert bool(changed_films)==(variant=='pad'),(variant,changed_films)
            reports[role]={'graphs':len(rows),'changed':changed,'changed_films':changed_films,
                           'movie_bytes':{k:len(v) for k,v in films.items()},
                           'programs':{n:subprocess.check_output(['readelf','-n',dest/n],text=True).split('Build ID: ')[1].split()[0] for n in ('ffmpeg','ffprobe','actor')}}
            (out/'result.json').write_text(json.dumps(reports,indent=2)+'\n')
            print(issuer.name,role,len(rows),len(changed),len(changed_films),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('repo','issuer','compiler','film','out'):p.add_argument(n,type=Path)
    run(**vars(p.parse_args()))
