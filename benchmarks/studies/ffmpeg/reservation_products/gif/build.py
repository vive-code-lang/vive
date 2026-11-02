"""Build the two FFmpeg SDKs and relink the GIF/TIFF registrations used by each study."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

from reservation_products.provider import checked_archive
from reservation_products.sdk import command, configured, link_tool, registered_units

HERE = Path(__file__).resolve().parent
FLAGS = [
    '--disable-autodetect', '--disable-everything', '--disable-debug', '--disable-doc',
    '--disable-ffplay', '--enable-pic', '--enable-version3', '--enable-protocol=file,pipe',
    '--enable-muxer=gif,image2,image2pipe,rawvideo,framecrc,framemd5,null',
    '--enable-parser=gif', '--enable-filter=scale,format,fps,transpose,setpts',
]
COMPONENTS = {
    'lzw': ['libavcodec/lzw', 'libavcodec/lzwenc'],
    'gif_images': ['libavcodec/gif', 'libavcodec/gifdec'],
    'gif_demux': ['libavformat/gifdec'],
    'gif_parser': ['libavcodec/gif_parser'],
    'gif_mux': ['libavformat/gif'],
}


def sdk(args, tiff):
    family = 'gif-tiff' if tiff else 'gif'
    folder = args.cache/'historical/reservation-products/gif-sdk'/family
    codecs = 'gif,tiff,rawvideo,pgmyuv' if tiff else 'gif,rawvideo,pgmyuv'
    demuxers = 'gif,image2,image2pipe,' + ('image_tiff_pipe,' if tiff else '') + 'rawvideo'
    flags = [*FLAGS, '--enable-demuxer='+demuxers, '--enable-decoder='+codecs, '--enable-encoder='+codecs]
    return configured(folder, args.archive, args.cc, flags, args.jobs)


def provider(study, args, role, target):
    return checked_archive(args, study.source(args.sources, role), target, study.manifest['sources'][role]['port'])


def registrations(study, args, arm, source, build, out):
    tiff = study.id == 'gif-lzw'
    product = study.manifest['products'][arm]
    providers = product.get('providers', [])
    definitions = study.manifest['sources']
    archives = [provider(study, args, role, out/role) for role in providers]
    names = list(product.get('components', []))
    patches = [study.directory/path for path in product.get('patches', [])]
    if 'source_patch' in product:
        role, filename = product['source_patch']
        patches.append(study.source(args.sources, role)/'ports/ffmpeg'/definitions[role]['port']/filename)
    flags = ['-fPIC']
    for role in providers:
        port = definitions[role]['port']
        names.extend(COMPONENTS[port])
        patches.append(study.source(args.sources, role)/'ports/ffmpeg'/port/'ffmpeg.patch')
        flags.extend(['-DCONFIG_LIBVIVE_'+port.upper()+'=1', '-I'+str(out/role)])
    objects = registered_units(build, source, out, names, patches, flags)
    for tool in ('ffmpeg', 'ffprobe'):
        link_tool(build, tool, out/tool, objects if providers or patches else [], archives, out/'build.log')
    if tiff:
        command([args.cc, '-shared', '-Wl,-Bsymbolic', '-Wl,-z,defs', '-o', out/'codec.so',
                 *objects, *archives, build/'libavutil/libavutil.a', '-lm', '-pthread', '-ldl'],
                build, out/'build.log')
        command([args.cc, '-O3', HERE/'lzw/bench.c', '-ldl', '-o', out/'bench'], build, out/'build.log')
        command([args.cc, '-O2', '-Wl,--wrap=av_mallocz', HERE/'lzw/state.c', *objects, *archives,
                 build/'libavutil/libavutil.a', '-lm', '-pthread', '-ldl', '-o', out/'state'],
                build, out/'build.log')
        (out/'state.json').write_bytes(subprocess.check_output([out/'state']))
    elif 'client' in study.manifest:
        command([args.cc, '-O3', '-I', source, '-I', build, study.directory/study.manifest['client'],
                 *objects, *archives, build/'libavformat/libavformat.a', build/'libavcodec/libavcodec.a',
                 build/'libavutil/libavutil.a', '-lm', '-pthread', '-ldl', '-o', out/'bench'],
                build, out/'build.log')
    imports = {obj.stem: [line.split()[-1] for line in subprocess.check_output(['nm', '-u', obj], text=True)
                         .splitlines() if 'vive_' in line] for obj in objects}
    (out/'registered.json').write_text(json.dumps({
        'ffmpeg_revision': 'n8.1.1', 'profile': arm, 'port_base': study.manifest['sources'][providers[-1]]['revision']
        if providers else 'FFmpeg n8.1.1', 'core_revision': (study.source(args.sources, study.manifest['compiler'])/'revision').read_text().strip(),
        'registrations': imports,
    }, indent=2)+'\n')


def build(study, args):
    source, compiled = sdk(args, study.id == 'gif-lzw')
    for arm in args.arm or study.manifest['arms']:
        out = study.output(args.cache)/arm
        out.mkdir(parents=True, exist_ok=True)
        registrations(study, args, arm, source, compiled, out)
    from reservation_products.gif.media import prepare
    prepare(study, args)
