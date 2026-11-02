import json
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import shutil
import sys

from benchmarks.source_patches import apply_patch, source_cache
from reservation_products.filters import common
from reservation_products.filters.build import command, make_recipe, sdk, source_tree
from reservation_products.filters.registered import compile_provider


def ffplay_sdk(args, origin):
    explicit = args.tools.get('ffplay-'+origin+'-sdk')
    if explicit:
        return explicit
    donor = sdk(args,origin)
    if '#define CONFIG_FFPLAY 1' in (donor/'config.h').read_text():
        target = donor
    else:
        target = args.cache/'ffplay-sdk'/origin
        target.mkdir(parents=True,exist_ok=True)
        if not (target/'config.h').is_file():
            command([source_tree(donor)/'configure','--cc='+str(args.cc),'--disable-doc','--disable-network',
                     '--disable-autodetect','--enable-sdl2','--enable-ffplay','--enable-pthreads'],cwd=target)
    if not (target/'ffplay_g').is_file():
        command(['make','-j'+str(args.jobs),'ffplay_g'],cwd=target)
    return target


def local_module(study, name):
    spec = spec_from_file_location('ffplay_'+name,study.directory/(name+'.py'))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def member_patches(study, package, role):
    if 'native_patch' in role:
        yield study.directory/role['native_patch']
    yield package/'ffmpeg.patch'


def product_directory(study, sources, dest):
    role = study.manifest['frontends'].get(dest.name)
    if role is None:
        return dest
    project = dest/'project' if role['provider'] else study.source(sources, role['source'])
    package = project/'ports/ffmpeg/play'/role['component']
    probes = [(dest/'source', patch, '--unidiff-zero', '--include=fftools/ffplay.c')
              for patch in member_patches(study, package, role) if patch.is_file()]
    return source_cache(dest, 'registered', probes)


def build_actor(study,args,root,origin,name,role):
    dest = product_directory(study, args.sources, study.output(args.cache)/origin/name)
    dest.mkdir(parents=True,exist_ok=True)
    source = source_tree(root)
    target = dest/'source/fftools/ffplay.c'
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source/'fftools/ffplay.c',target)
    component = role['component']
    spec = {'package':'play/'+component,'module':'play.'+component+'.build','provider_arguments':['native','runtime','cc']}
    if role['provider']:
        _, package, provider = compile_provider(study,args,spec,role,dest)
    else:
        package = study.source(args.sources,role['source'])/'ports/ffmpeg/play'/component
        provider = None
    for patch in member_patches(study, package, role):
        apply_patch(target.parents[1], patch, '--unidiff-zero', '--include=fftools/ffplay.c', '--whitespace=nowarn')
    feature = 'CONFIG_LIBVIVE_FFPLAY_'+role['feature']
    features = dict.fromkeys(re.findall(r'\bCONFIG_LIBVIVE_\w+',target.read_text()),0)
    features[feature] = int(role['provider'])
    features.update(role.get('features',{}))
    switches = ''.join(f'\n#undef {key}\n#define {key} {value}\n' for key,value in features.items())
    (dest/'config.h').write_text((root/'config.h').read_text()+switches)
    compile_template = make_recipe(root,'fftools/ffplay.o','src/fftools/ffplay.c',' -c ')
    link_template = make_recipe(root,'ffplay_g','fftools/ffplay.o',' -o ffplay_g ')
    recipes = {}
    for probe, record in role['probes'].items():
        path = study.directory/record['file'] if 'file' in record else target
        if record.get('instrument') == 'picture-front':
            client = dest/(probe+'.c')
            client.write_text(local_module(study,'front_instrument').source(target.read_text(),study.directory/'actors'))
        elif record.get('instrument') in ('visual-clock','subtitle-retirement'):
            instrument = local_module(study,'late_instrument')
            client = dest/(probe+'.c')
            if record['instrument']=='visual-clock':
                client.write_text(instrument.visual(target.read_text(),study.directory/'actors'))
            else:
                client.write_text(instrument.retirement(target.read_text(),dest,provider))
        elif path.suffix=='.inc':
            client = dest/(probe+'.c')
            client.write_text(f'int ffplay_original_main(int,char **);\n#define main ffplay_original_main\n#include "{target}"\n#undef main\n#include "{path}"\n')
        else:
            client = path
        obj=dest/(probe+'.o'); program=dest/probe
        cc=compile_template.copy(); cc[0]=str(args.cc); cc[cc.index('src/fftools/ffplay.c')]=str(client)
        cc[cc.index('-o')+1]=str(obj); cc[cc.index('-MF')+1]=str(obj.with_suffix('.d'))
        cc[1:1]=['-I'+str(dest),'-I'+str(study.directory/'actors'),'-I'+str(source/'fftools'),'-ffunction-sections','-fdata-sections',
                 *(['-I'+str(provider)] if provider else []),*record.get('cflags',[])]
        if record.get('surfaces'): cc.extend(['-include',str(study.directory/'actors/renderer-proof.h')])
        if 'include_macro' in record: cc.append('-D'+record['include_macro']+'="'+str(target)+'"')
        command(cc,cwd=root)
        extras = []
        extra_recipes = []
        for observer in record.get('objects',[]):
            source_file = study.directory/observer
            object_file = dest/(source_file.stem+'.o')
            build_observer = [str(args.cc),'-O2','-fPIC','-g','-I'+str(source),'-I'+str(root),
                              '-I/usr/include/SDL2','-c',str(source_file),'-o',str(object_file)]
            command(build_observer,cwd=root)
            extras.append(str(object_file)); extra_recipes.append(build_observer)
        if 'observer' in record:
            build_observer = [str(args.cc),'-O2','-fPIC','-shared',str(study.directory/record['observer']),
                              '-o',str(dest/'device-observer.so'),'-lSDL2','-ldl']
            command(build_observer,cwd=root)
            extra_recipes.append(build_observer)
        ld=link_template.copy();ld[0]=str(args.cc);ld[ld.index('fftools/ffplay.o')]=str(obj);ld[ld.index('-o')+1]=str(program)
        ld[1:1]=['-Wl,--gc-sections',*extras,*record.get('link_flags',[])]
        if record.get('surfaces'): ld.append('-Wl,--wrap=SDL_RenderPresent')
        if provider: ld.extend(sorted(provider.glob('*.a')))
        command(ld,cwd=root)
        recipes[probe] = {'compile':cc,'observers':extra_recipes,'link':ld}
    (dest/'receipt.json').write_text(json.dumps({'origin':origin,'role':name,'sdk':str(root),'provider':str(provider),
        'feature':feature,'source':role['source'],'probes':list(role['probes']),'commands':recipes},indent=2,default=str)+'\n')


def build(study,args):
    for origin in common.ORIGINS:
        roles = [(name,role) for name,role in study.manifest['frontends'].items()
                 if not args.arm or name in args.arm or origin+'-'+name in args.arm]
        if roles:
            root=ffplay_sdk(args,origin)
            for name,role in roles: build_actor(study,args,root,origin,name,role)
            fixture_program = study.output(args.cache)/origin/'fixture-ffmpeg'
            if not fixture_program.exists(): fixture_program.symlink_to(sdk(args,origin)/'ffmpeg')


def jobs(study,products,work):
    from model import Job
    from reservation_products.filters.marked_jobs import counters
    result=[]
    for origin in common.ORIGINS:
        selected = [job for job in study.manifest['callbacks'] if common.requested(products,origin+'-'+job['name'])]
        needed = {arg for job in selected for arg in job.get('args',[]) if isinstance(arg,str) and arg.startswith('@')}
        if any(job.get('event','').startswith('pump-') for job in selected): needed.add('@pump')
        if any(job.get('event')=='spectrum-column' for job in selected): needed.add('@sound')
        clips = local_module(study,'media').inputs(study,products,work,origin,needed) if needed else {}
        for job in selected:
            name=origin+'-'+job['name']
            if not common.requested(products,name):continue
            argv=[clips.get(a,a) for a in job.get('args',[])]
            proof_args=[clips.get(a,a) for a in job.get('proof_args',job.get('args',[]))]
            env=['env','SDL_VIDEODRIVER=dummy','SDL_AUDIODRIVER=dummy','SDL_RENDER_DRIVER=software']
            env.extend(k+'='+str(v) for k,v in job.get('env',{}).items())
            count={};proof={}
            for label,variant in job['roles'].items():
                prefix=origin+'-'+variant+'-'
                if 'event' in job:
                    executable = study.exe(products,prefix+job['probe'])
                    observer = study.exe(products,prefix+'device-observer') if job['event'].startswith('pump-') or job['event']=='spectrum-column' else '-'
                    fixture_key = {'pump-audio':'@pump','pump-video':'@pump','spectrum-column':'@sound',
                                   'subtitle-retirement-synthetic':'@subtitle','subtitle-retirement-original':'@subtitle-original'}.get(job['event'])
                    fixture = clips.get(fixture_key,'-')
                    tail = [job['event'],label,executable,observer,fixture,work/(name+'-'+label)]
                    count[label]=[*env,sys.executable,study.directory/'play_event.py','measure',*tail]
                    proof_exe = study.exe(products,prefix+job.get('proof_probe',job['probe']))
                    proof[label]=[*env,sys.executable,study.directory/'play_event.py','proof',*tail[:2],proof_exe,*tail[3:]]
                    continue
                count[label]=[*env,sys.executable,study.directory.parent/'marked.py',job['marker'],
                              study.exe(products,prefix+job['probe']),*argv]
                proof[label]=[*env,study.exe(products,prefix+job.get('proof',job['probe'])),*proof_args]
                if job.get('option_witness'):
                    checked=str(int(study.manifest['frontends'][variant]['provider']))
                    proof[label]=[*env,sys.executable,study.directory/'option_witness.py',
                                  study.exe(products,prefix+job['probe']),checked,work/(name+'-'+label+'-options'),*proof_args]
            result.append(Job(name,count,Path.read_bytes,job['units'],job['unit'],qualification=proof,inner_timer=counters))
    return result
