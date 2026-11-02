"""Issue and link the checked exports used by each historical VCR1 registration."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

from reservation_products.images.download import fetch
from reservation_products.images.linked_client import link
from reservation_products.images.registered_avi.build import BASE_FLAGS
from reservation_products.prepare import source_exporter
from reservation_products.sdk import command,configured,link_tool,registered_units

HERE = Path(__file__).resolve().parent
ROOTS = ('vcr1_shape','vcr1_plane','vcr1_disjoint','vcr1_pairs','vcr1_row')


def issue(study,args,out,source,issuer):
    dest = out/'issued'/(source+'-'+issuer)
    archive = dest/'libvive_vcr1.a'
    roots = study.manifest['exports']
    members = ['vive_'+root+'.o' for root in roots]
    if archive.is_file() and subprocess.check_output(['ar','t',archive],text=True).splitlines()==members:
        return dest
    dest.mkdir(parents=True,exist_ok=True)
    project = study.source(args.sources,source)
    package = project/'ports/ffmpeg/vcr1'
    core = study.source(args.sources,issuer)/'core'
    compiler = args.tools.get(issuer) or (args.native_c if issuer==study.manifest['compiler'] else source_exporter(study,args,issuer))
    env = os.environ|{'VIVE_STDLIB':str(project/'core/std'),'LEAN_NUM_THREADS':'1'}
    objects = []
    for root in roots:
        symbol = 'vive_'+root
        emitted,obj = dest/(symbol+'.c'),dest/(symbol+'.o')
        with emitted.open('wb') as output,(out/'build.log').open('ab') as errors:
            subprocess.run([compiler,'export',package/'vcr1.vive',root,symbol],cwd=core,env=env,stdout=output,stderr=errors,check=True)
        command([args.cc,'-std=c11','-O3','-fPIC','-I',core/'runtime','-include',package/'vcr1_vive.h',
                 '-c',emitted,'-o',obj],core,out/'build.log')
        objects.append(obj)
    with tempfile.TemporaryDirectory(dir=dest) as temporary:
        complete = Path(temporary)/archive.name
        command(['ar','rcs',complete,*objects],dest,out/'build.log')
        complete.replace(archive)
    return dest


def build(study,args):
    m = study.manifest
    out = study.output(args.cache)
    out.mkdir(parents=True,exist_ok=True)
    held_source,held_issuer = m['held_source'],m['compiler']
    held = issue(study,args,out,held_source,held_issuer)
    project = study.source(args.sources,held_source)
    package = project/'ports/ffmpeg/vcr1'
    requested = args.arm or [*m['arms'],*m.get('qualification_arms',[])]
    for origin in dict.fromkeys(a.split('-',1)[0] for a in requested):
        roles = [a.split('-',1)[1] for a in requested if a.startswith(origin+'-')]
        real = list(dict.fromkeys(m['variants'][r].get('same_as',r) for r in roles))
        archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz','https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
        upstream,sdk = configured(args.cache/'historical/registered-avi-products/vcr1'/origin,archive,args.cc,[*BASE_FLAGS,*m['ffmpeg_flags']],args.jobs)
        callback = registered_units(sdk,upstream,out/'callbacks'/origin,m['components'],[package/'ffmpeg.patch'],
                                    ['-I'+str(package),'-I'+str(project/'ports/ffmpeg/avutil'),'-DCONFIG_LIBVIVE_VCR1=1'])
        for role in real:
            variant = m['variants'][role]
            actor = out/(origin+'-'+role)
            actor.mkdir(exist_ok=True)
            objects,archives = [],[]
            if variant:
                issued = issue(study,args,out,variant['source'],variant['issuer'])
                matched = actor/'libvive_vcr1.a'
                if m.get('replace_exports'):
                    shutil.copyfile(held/'libvive_vcr1.a',matched)
                    changed = [issued/('vive_'+root+'.o') for root in m['replace_exports']]
                    command(['ar','r',matched,*changed],actor,out/'build.log')
                else:
                    shutil.copyfile(issued/'libvive_vcr1.a',matched)
                objects,archives = callback,[matched]
            for tool in ('ffmpeg','ffprobe'):
                link_tool(sdk,tool,actor/tool,objects,archives,out/'build.log')
            resident_source = study.directory/'resident.c' if study.id=='vcr1-compiler-carry' else HERE.parent/'vcr1-decode/resident.c'
            link(project,sdk,resident_source,actor/'resident',out/'build.log',objects,archives,('-O2',))
            shutil.copy2(actor/'resident',actor/'profile-resident')
            shutil.copy2(actor/'resident',actor/'pc-resident')
            command(['strip',actor/'resident'],actor,out/'build.log')
        for role in roles:
            target = m['variants'][role].get('same_as')
            if target:
                actor = out/(origin+'-'+role)
                actor.mkdir(exist_ok=True)
                for tool in ('ffmpeg','ffprobe','resident','profile-resident','pc-resident'):
                    shutil.copy2(out/(origin+'-'+target)/tool,actor/tool)
