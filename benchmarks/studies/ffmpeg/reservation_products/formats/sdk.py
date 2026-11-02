# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build independently configured FFmpeg SDKs and relink their real registered objects."""
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import urllib.request

FFMPEG = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
ORIGINS = ('official', 'git')
OPTIONS = [
    '--disable-everything', '--disable-doc', '--disable-debug', '--disable-autodetect', '--disable-x86asm',
    '--disable-network', '--enable-ffmpeg', '--enable-ffprobe', '--enable-avformat', '--enable-avcodec',
    '--enable-avutil', '--enable-avfilter', '--enable-swscale', '--enable-swresample', '--enable-protocol=file,pipe',
    '--enable-demuxer=av1,obu,ivf,mov,matroska,brstm,bfstm,vividas,mpegps,mpegts,rawvideo,mp3,wav,pcm_s16le,flac,nut,argo_cvg,fourxm',
    '--enable-muxer=obu,ivf,mpeg1system,mpeg1vcd,mpeg2vob,mpeg2svcd,mpeg2dvd,data,framecrc,framemd5,null,matroska,wav,pcm_s16le,flac,rawvideo,nut,argo_cvg,mov,mp4',
    '--enable-bsf=av1_frame_merge,av1_frame_split,extract_extradata', '--enable-parser=av1,mpegvideo,mpegaudio',
    '--enable-decoder=av1,rawvideo,mpeg1video,mpeg2video,mp2,mp3,pcm_s16le,flac,vorbis,adpcm_thp,adpcm_thp_le,adpcm_psx,hevc,ffv1,fourxm',
    '--enable-encoder=rawvideo,mpeg1video,mpeg2video,mp2,pcm_s16le,flac,ffv1',
    '--enable-filter=anull,aformat,aresample,null,format,scale',
]


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def apply(tree, patch, *options):
    run(['git', 'apply', '--whitespace=nowarn', *options, patch], cwd=tree,
        env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent)))



def issuer(study, args):
    return args.tools.get('issuer-core', args.core)


def sdk(args, origin, profile="format-sdks", extra=(), *, options=OPTIONS):
    if origin + '-stock' in args.tools:
        return args.tools[origin + '-stock']
    root = args.cache / 'historical/reservation-products' / profile / origin
    tree, build = root / 'source', root / 'build'
    if (build / 'ffprobe').is_file():
        return build
    archive = args.archive if origin == 'git' else args.tools.get('official-archive', args.cache / 'ffmpeg-8.1.1.tar.xz')
    if not archive.is_file():
        url = ('https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/' + FFMPEG if origin == 'git' else
               'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
        archive.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as reply, archive.open('wb') as output:
            shutil.copyfileobj(reply, output)
    tree.mkdir(parents=True, exist_ok=True)
    build.mkdir(exist_ok=True)
    run(['tar', '-xf', archive, '--strip-components=1', '-C', tree])
    with (root / 'build.log').open('w') as log:
        run([tree / 'configure', *options, *extra, '--cc=' + args.cc], cwd=build, stdout=log, stderr=subprocess.STDOUT)
        run(['make', '-j' + str(args.jobs), 'ffmpeg', 'ffprobe'], cwd=build, stdout=log, stderr=subprocess.STDOUT)
    return build


def vp9_audio_sdk(args, origin):
    codecs = ['pcm_' + kind + endian for kind in ('s16', 's24', 's32', 'f32', 'f64')
              for endian in ('le', 'be')] + ['pcm_s8', 'pcm_u8', 'pcm_alaw', 'pcm_mulaw']
    extra = ['--enable-demuxer=ircam,sox', '--enable-muxer=ircam,sox,crc,pcm_s32le',
             '--enable-parser=vp9', '--enable-bsf=vp9_raw_reorder,vp9_superframe,vp9_superframe_split',
             '--enable-decoder=' + ','.join(['vp9', *codecs]), '--enable-encoder=' + ','.join(codecs)]
    return sdk(args, origin, 'format-vp9-audio-sdks', extra)


def recipe(build, target, changed):
    result = subprocess.check_output(['make', '-snW', changed, 'V=1', target], cwd=build, text=True)
    line, = (line for line in result.splitlines() if ' -o ' + target + ' ' in line)
    return shlex.split(line)


def archives(build, destination, patches, flags, new_units=None):
    """Recompile the changed C units and consumers of changed headers from the stock make recipes."""
    upstream = (build / 'src').resolve()
    tree = destination / 'upstream'
    if isinstance(patches, Path):
        patches = [patches]
    paths = set(path for patch in patches for path in re.findall(r'^--- a/(\S+)', patch.read_text(), re.M))
    added = set(path for patch in patches for path in re.findall(r'^--- /dev/null\n\+\+\+ b/(\S+)', patch.read_text(), re.M))
    for path in paths:
        (tree / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(upstream / path, tree / path)
    for parent in {Path(path).parent for path in paths if '/' in path}:
        for header in (upstream / parent).glob('*.h'):
            staged = tree / parent / header.name
            if not staged.exists():
                staged.symlink_to(header)
    for patch in patches:
        apply(tree, patch, '--exclude=configure')
    headers = [p for p in paths if p.endswith('.h')]
    units = set(Path(p) for p in paths | added if p.endswith('.c'))
    for dep in build.glob('lib*/**/*.d'):
        if any(header in dep.read_text() for header in headers):
            units.add(dep.relative_to(build).with_suffix('.c'))
    libraries = {}
    for path in sorted(units):
        obj = path.with_suffix('.o')
        template = Path((new_units or {}).get(str(path), path))
        if not (build / template.with_suffix('.o')).is_file():
            continue
        original = 'src/' + str(template)
        if not (tree / path).exists():
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(upstream / path, tree / path)
        target = destination / obj
        target.parent.mkdir(parents=True, exist_ok=True)
        command = recipe(build, str(template.with_suffix('.o')), original)
        command[1:1] = ['-I' + str(tree), '-I' + str(tree / path.parent), '-I' + str(upstream / path.parent),
                        *['-I' + str(upstream / Path(h).parent) for h in headers], *flags]
        command[command.index(original)] = str(tree / path)
        for option, value in (('-o', target), ('-MF', target.with_suffix('.d')), ('-MT', target)):
            command[command.index(option) + 1] = str(value)
        run(command, cwd=build)
        library = path.parts[0]
        if library == 'fftools':
            libraries[str(obj)] = target
            continue
        if library not in libraries:
            libraries[library] = destination / (library + '.a')
            shutil.copyfile(build / library / (library + '.a'), libraries[library])
        run(['ar', 'rcs', libraries[library], target])
    return libraries


def provider(port, core, cc, output, module, function='library', **options):
    command = ('import importlib,json,sys; from pathlib import Path; '
               'm=importlib.import_module(sys.argv[1]); '
               'getattr(m,sys.argv[2])(Path(sys.argv[3]),Path(sys.argv[4]),sys.argv[5],Path(sys.argv[6]),'
               '**json.loads(sys.argv[7]))')
    import json
    run([sys.executable, '-c', command, module + '.build', function, output, core / '.lake/build/bin/nativeC',
         cc, core / 'runtime', json.dumps(options)],
        env=dict(os.environ, PYTHONPATH=str(port / 'ports/ffmpeg'), VIVE_STDLIB=str(port / 'core/std')))


def observation(path):
    import hashlib
    return {'bytes': path.stat().st_size, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def counter_result(path):
    import json
    return json.loads(path.read_text())


def link(build, destination, libraries=None, providers=(), client=None, program='ffprobe', flags=(), wraps=(), objects=()):
    target = program + '_g'
    command = recipe(build, target, 'libavformat/libavformat.a')
    command[command.index(target)] = str(destination)
    replacements = libraries or {}
    for name, path in replacements.items():
        if name.startswith('lib'):
            command[command.index('-l' + name.removeprefix('lib'))] = str(path)
        elif not client and name in command:
            command[command.index(name)] = str(path)
    if client:
        obj = destination.with_suffix('.o')
        run([command[0], '-O2', '-I', build, '-I', build / 'src', *flags, '-c', client, '-o', obj])
        command = [word for word in command if not (word.startswith('fftools/') and word.endswith('.o'))]
        index = command.index(str(destination)) + 1
        command[index:index] = [str(obj), *[str(replacements.get(name, name)) for name in objects]]
    command.extend(providers)
    command.extend('-Wl,--wrap=' + name for name in wraps)
    run(command, cwd=build)
