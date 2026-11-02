"""Rebuild a registered FFmpeg member against a single upstream source SDK."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import urllib.request

from benchmarks.source_patches import apply_patch, source_cache
from model import ROOT

FATE = 'https://fate-suite.ffmpeg.org/audio-reference/luckynight_2ch_44kHz_s16.wav'
OFFICIAL = 'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz'
GIT = 'https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/refs/tags/n8.1.1'
PACKAGES = {'color-filters':'color_keys', 'silencedetect':'silencedetect', 'volumedetect':'volumedetect'}
MEMBERS = {'color-filters':('vf_colorkey', 'vf_chromakey'), 'silencedetect':('af_silencedetect',),
           'volumedetect':('af_volumedetect',)}


def command(argv, **options):
    return subprocess.run(list(map(str, argv)), check=True, **options)


def retrieve(url, target):
    if not target.is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as source, target.open('wb') as output:
            shutil.copyfileobj(source, output)
    return target


def sdk(args, origin):
    if origin+'-sdk' in args.tools:
        return args.tools[origin+'-sdk']
    target = args.cache/'filter-sdk'/origin
    if (target/'ffmpeg').is_file():
        return target
    archive = args.archive if origin == 'git' else args.tools.get('official-archive')
    if archive is None:
        url, filename = (GIT, 'n8.1.1.tar.gz') if origin == 'git' else (OFFICIAL, 'ffmpeg-8.1.1.tar.xz')
        archive = retrieve(url, args.cache/'filter-sdk'/filename)
    source = target/'source'
    source.mkdir(parents=True, exist_ok=True)
    command(['tar', '-xf', archive, '--strip-components=1', '-C', source])
    command([source/'configure', '--cc='+str(args.cc), '--disable-debug', '--disable-doc', '--disable-network',
             '--disable-autodetect', '--disable-ffplay', '--enable-gpl', '--enable-pthreads'], cwd=target)
    command(['make', '-j'+str(args.jobs), 'ffmpeg'], cwd=target)
    return target


def waveform(study, args, program):
    target = study.output(args.cache)/'inputs/luckynight.f32le'
    target.parent.mkdir(exist_ok=True)
    if 'luckynight' in args.inputs:
        shutil.copyfile(args.inputs['luckynight'], target)
    elif not target.is_file():
        source = args.inputs.get('luckynight-wav') or retrieve(FATE, args.cache/'filter-sdk/luckynight.wav')
        command([program, '-v', 'error', '-ss', '1', '-i', source, '-t', '0.2', '-ar', '48000', '-ac', '2',
                 '-f', 'f32le', '-y', target])


def make_recipe(root, target, prerequisite, marker):
    lines = command(['make', '-s', '-n', '-W', prerequisite, 'V=1', target], cwd=root,
                    stdout=subprocess.PIPE, text=True).stdout.splitlines()
    return next(shlex.split(line) for line in lines if marker in line)


def actor_source(study, args, role, dest):
    family = study.id
    package = Path('ports/ffmpeg/avfilter')/PACKAGES[family]
    project = dest/'project'
    shutil.copytree(study.source(args.sources, 'support')/'ports', project/'ports', dirs_exist_ok=True)
    shutil.copytree(study.source(args.sources, 'prior')/package, project/package, dirs_exist_ok=True)
    selected = study.source(args.sources, 'selected')/package
    p = project/package
    if role.startswith('selected'):
        shutil.copytree(study.source(args.sources, 'selected')/'ports', project/'ports', dirs_exist_ok=True)
    elif family == 'silencedetect' and role in ('adjacent', 'increment'):
        f = 'ffmpeg.patch' if role == 'adjacent' else 'silencedetect.vive'
        shutil.copyfile(selected/f, p/f)
    elif family == 'volumedetect' and role not in ('stock', 'prior'):
        command(['patch', '-s', '-p0', '-i', study.directory/'variants'/f'{role}.patch'], cwd=p)
    core = project/'core'
    if core.is_symlink():
        core.unlink()
    for name in ('std', 'runtime'):
        shutil.copytree(args.core/name, core/name, dirs_exist_ok=True)
    for label in ('support', 'prior', 'selected') if role.startswith('selected') else ('support', 'prior'):
        source = study.source(args.sources, label)/'core'
        if source.is_dir():
            shutil.copytree(source, core, dirs_exist_ok=True)
    return project, p


def provider(study, args, project, package, role, dest):
    out = dest/'provider'
    module = 'avfilter.'+PACKAGES[study.id]+'.build'
    script = ('from importlib import import_module; from pathlib import Path; import sys; '
              'sys.path.insert(0, sys.argv[1]); import_module(sys.argv[2]).library('
              'Path(sys.argv[3]), Path(sys.argv[4]), sys.argv[5], Path(sys.argv[6]))')
    env = os.environ | {'VIVE_STDLIB':str(project/'core/std')}
    command([sys.executable, '-I', '-c', script, project/'ports/ffmpeg', module, out, args.native_c,
             args.cc, project/'core/runtime'], env=env)
    if role.endswith('-inline'):
        source = package/'silencedetect.vive'
        argv = [args.native_c, 'export-local', '--host-prototypes', source]
        for name in ('silence_integer_quiet','silence_transition','silence_frame'):
            argv += [name, 'vive_'+name]
        for dep in (source, package.parent/'flow/link_status.vive', package.parent/'flow/link_frames.vive'):
            argv += ['--trust-foreign-module', dep]
        with (out/'include/silencedetect_adapter_exports/checked.h').open('w') as header:
            command([*argv,'--inline-private'], stdout=header, env=env)
    return out


def source_tree(root):
    return root/'src' if (root/'src/libavfilter').is_dir() else root


def member_patches(study, project, package, role, dest):
    if study.id in ('silencedetect', 'volumedetect') and not (dest/'libavutil/audio_frame_range.h').is_file():
        yield project/'ports/ffmpeg/avfilter/adelay/native.patch', ['--include=libavutil/audio_frame_range.h']
    flags = ['--include=libavfilter/' + name + '.c' for name in MEMBERS[study.id]]
    yield package/'native.patch', flags
    if role != 'stock':
        yield package/'ffmpeg.patch', flags


def product_directory(study, sources, dest):
    project = dest/'project'
    package = project/'ports/ffmpeg/avfilter'/PACKAGES[study.id]
    probes = ((dest, patch, *flags) for patch, flags in member_patches(study, project, package, dest.name, dest)
              if patch.is_file())
    return source_cache(dest, 'registered', probes)


def build_actor(study, args, root, origin, role):
    dest = product_directory(study, args.sources, study.output(args.cache)/origin/role)
    dest.mkdir(parents=True, exist_ok=True)
    project, package = actor_source(study, args, role, dest)
    selected = role != 'stock'
    lib = provider(study, args, project, package, role, dest) if selected else None
    source = source_tree(root)
    member_dir = dest/'libavfilter'
    member_dir.mkdir(exist_ok=True)
    names = MEMBERS[study.id]
    for name in names:
        shutil.copyfile(source/'libavfilter'/f'{name}.c', member_dir/f'{name}.c')
    for patch, flags in member_patches(study, project, package, role, dest):
        if patch.is_file():
            apply_patch(dest, patch, *flags)
    objects = []
    recipes = {}
    macro = 'CONFIG_LIBVIVE_'+PACKAGES[study.id].upper()
    for name in names:
        rel = 'libavfilter/'+name
        cmd = make_recipe(root, rel+'.o', ('src/' if (root/'src').is_dir() else '')+rel+'.c', ' -c ')
        cmd[0] = str(args.cc)
        obj = dest/(name+'.o')
        cmd[cmd.index('-o')+1] = str(obj)
        if '-MF' in cmd:
            cmd[cmd.index('-MF')+1] = str(obj.with_suffix('.d'))
        index = next(i for i,a in enumerate(cmd) if a.endswith(rel+'.c'))
        cmd[index] = str(member_dir/(name+'.c'))
        cmd[1:1] = ['-I'+str(dest), '-I'+str(source/'libavfilter'), '-I'+str(source/'libavutil'), '-D'+macro+'='+str(int(selected))]
        if lib:
            cmd[1:1] = ['-I'+str(lib/'include')]
        if selected and study.id == 'color-filters':
            flags = next(line.split('CFLAGS += ', 1)[1] for line in patch.read_text().splitlines()
                         if line.startswith('+') and 'vf_colorkey.o: CFLAGS +=' in line)
            cmd.extend(shlex.split(flags))
        command(cmd, cwd=root)
        recipes[name] = cmd
        objects.append(str(obj))
    link = make_recipe(root, 'ffmpeg_g', 'libavfilter/libavfilter.a', ' -o ffmpeg_g ')
    link[0] = str(args.cc)
    libs = [str(p) for p in sorted(lib.glob('libvive_*.a'))] if lib else []
    link[1:1] = objects
    link += libs
    if study.id == 'color-filters':
        cli = link.copy()
        cli[cli.index('-o')+1] = str(dest/'ffmpeg')
        command(cli, cwd=root)
        recipes['ffmpeg'] = cli
    client = [a for a in link if not (a.startswith('fftools/') and a.endswith('.o'))]
    if study.id == 'color-filters':
        client.append('-Wl,--wrap=ff_filter_execute')
    programs = [('bench', [])]
    if study.id == 'silencedetect':
        programs.append(('proof', ['-DVIVE_FILTER_PROOF']))
    for name, flags in programs:
        obj = dest/(name+'.o')
        command([args.cc, '-O2', '-D_GNU_SOURCE', *flags, '-I'+str(root), '-I'+str(source),
                 '-c', study.directory/'bench.c', '-o', obj])
        cmd = client.copy()
        cmd[1:1] = [str(obj)]
        cmd[cmd.index('-o')+1] = str(dest/name)
        command(cmd, cwd=root)
        recipes[name] = cmd
    (dest/'build.json').write_text(json.dumps({'origin':origin, 'role':role, 'compiler':str(args.native_c),
                                              'sdk':str(root), 'commands':recipes}, indent=2)+'\n')


def build(study, args):
    roles = sorted({k.split('-',1)[1].removesuffix('-proof').removesuffix('-cli') for k in study.manifest['arms']})
    for origin in ('git','official'):
        selected = [role for role in roles if not args.arm or role in args.arm or origin+'-'+role in args.arm]
        if not selected:
            continue
        root = sdk(args, origin)
        if study.id != 'color-filters':
            waveform(study, args, root/'ffmpeg')
        for role in selected:
            build_actor(study, args, root, origin, role)
