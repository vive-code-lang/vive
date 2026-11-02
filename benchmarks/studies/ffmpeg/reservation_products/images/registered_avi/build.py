"""Build both FFmpeg origins and replace only the registered components in each matched link."""
from pathlib import Path
import sys

from reservation_products import studies
from reservation_products.sdk import command, configured, link_tool, registered_units
from reservation_products.images.download import fetch
from reservation_products.images.linked_client import link

HERE = Path(__file__).resolve().parent
BASE_FLAGS = ['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-ffplay',
              '--disable-x86asm','--enable-pic','--enable-protocol=file,pipe','--enable-filter=scale,format']


def provider(study,args,output,role,codec,placement):
    project = study.source(args.sources,role)
    vendor = output/'providers'/(role+'-local' if placement=='local' else role)
    if not (vendor/('libvive_'+codec+'.a')).is_file():
        vendor.mkdir(parents=True,exist_ok=True)
        command([sys.executable,HERE/'provider.py',codec,project,vendor,args.native_c,args.cc,placement],
                project,output/'build.log')
    return project,vendor


def checked_units(study,args,output,origin,sdk,upstream,role,codec,units):
    placement = study.manifest.get('placement',{}).get(origin,'external')
    project,vendor = provider(study,args,output,role,codec,placement)
    objects = registered_units(sdk,upstream,output/'components'/origin/role,units,
                               [project/'ports/ffmpeg'/codec/'ffmpeg.patch'],
                               ['-I'+str(vendor),'-DCONFIG_LIBVIVE_'+codec.upper()+'=1'])
    return objects,[vendor/('libvive_'+codec+'.a')]


def build(study,args):
    m = study.manifest
    output = study.output(args.cache)
    output.mkdir(parents=True,exist_ok=True)
    sdks,backgrounds = {},{}
    for arm in args.arm or m['arms']:
        origin,role = arm.split('-',1)
        if origin not in sdks:
            archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                      'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
            sdks[origin] = configured(args.cache/'historical/registered-avi-products'/m['codec']/origin,archive,args.cc,
                                      [*BASE_FLAGS,*m['ffmpeg_flags']],args.jobs)
        upstream,sdk = sdks[origin]
        if origin not in backgrounds:
            bg = m.get('background')
            backgrounds[origin] = checked_units(study,args,output,origin,sdk,upstream,bg['role'],bg['codec'],bg['units']) if bg else ([],[])
        objects,archives = map(list,backgrounds[origin])
        source = m['reference_source'] if role=='stock' else role
        project = study.source(args.sources,source)
        if role!='stock':
            units,libs = checked_units(study,args,output,origin,sdk,upstream,source,m['codec'],m['components'])
            objects.extend(units)
            archives.extend(libs)
        actor = output/arm
        actor.mkdir(exist_ok=True)
        log = actor/'build.log'
        for program in ('ffmpeg','ffprobe'):
            link_tool(sdk,program,actor/program,objects,archives,log,symbols=role in m.get('unstripped_roles',()))
        if m.get('profile_ffmpeg'):
            link_tool(sdk,'ffmpeg',actor/'profile-ffmpeg',objects,archives,log,symbols=True)
        receiver = m.get('resident_source')
        source_file = study.source(args.sources,receiver['role'])/receiver['path'] if receiver else study.directory/'resident.c'
        link(project,sdk,source_file,actor/'resident',log,objects,archives,('-O2',))


def stripped(study,args):
    foundation = studies()[study.manifest['foundation']]
    arms = args.arm or study.manifest['arms']
    if any(not (foundation.output(args.cache)/arm/'ffmpeg').is_file() for arm in arms):
        from reservation_products.prepare import stage
        stage(foundation,args.repo,args.sources)
        foundation.driver().build(foundation,args)
    for arm in args.arm or study.manifest['arms']:
        actor = study.output(args.cache)/arm
        actor.mkdir(parents=True,exist_ok=True)
        original = foundation.output(args.cache)/arm
        for program in ('ffmpeg','ffprobe'):
            command(['strip','-o',actor/program,original/program],actor,actor/'build.log')
