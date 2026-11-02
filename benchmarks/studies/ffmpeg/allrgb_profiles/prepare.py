"""Build the original FFmpeg source graph and seven-member checked providers."""
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(HERE.parent)]
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import build_issuer, issuer_lock, public_bytes, restore_program
from reservation_products.filters.build import OFFICIAL, retrieve, source_tree

PORT = Path('ports/ffmpeg/avfilter/testsrc')
REVISIONS = {
    'historical': '611f3aca03c227f54bd24d2171dfa39f8aaf5fda',
    'carry': '611f3aca03c227f54bd24d2171dfa39f8aaf5fda',
    'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
    'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd',
}
EDITION = {
    26971: {'held': 'joined', 'new': 'widen'},
    27048: {'held': 'widen', 'new': 'counted'},
    27600: {'held': 'prior', 'new': 'selected'},
    27944: {'held': 'carry-prior', 'new': 'carry-selected'},
}
WIRE = json.loads((HERE / 'registered.json').read_text())
ORIGINAL = json.loads((HERE / 'originals.json').read_text())


def write(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(body)


def project(args, edition):
    revision = REVISIONS[edition]
    directory = args.cache / 'sources' / edition
    files = [str(PORT / name) for name in ('registered.c', 'ffmpeg.patch', 'vive_testsrc.h', 'allrgb_adapter.h')]
    for (_, name), body in public_bytes(args.repo, {(revision, name): (revision, name) for name in files}).items():
        write(directory / name, body)
    for name in ('descriptor.vive', 'rows.vive', 'allrgb.vive'):
        restore_program(args.repo, revision, str(PORT / name), directory)
    if edition == 'carry':
        apply_patch(directory, HERE / 'carry-signed-arithmetic.patch', '--whitespace=nowarn')
    return directory


def historical_sources(args, stages):
    with gzip.open(HERE / 'issued-c.json.gz', 'rt') as stream:
        units = json.load(stream)
    providers = ORIGINAL['provider_sources']
    requests = {(item['revision'], name) for label in stages for name, item in providers[label]['runtime'].items()}
    public = public_bytes(args.repo, {key: key for key in sorted(requests)})
    for label in stages:
        spec = providers[label]
        path = args.cache / 'sources' / label
        for name, body in units[spec['issued']].items():
            write(path / (name + '.c'), body.encode())
        for name, item in spec['runtime'].items():
            body = public[item['revision'], name]
            write(path / name, body)


def checked_call(argv, cwd=None, env=None, output=None):
    cmd = list(map(str, argv))
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode:
        raise RuntimeError(f"{cmd}\n{proc.stderr.decode(errors='replace')}")
    if output:
        write(output, proc.stdout)
    return {'argv': cmd, 'cwd': str(cwd) if cwd else None}


def stock_sdk(args):
    if args.sdk:
        return args.sdk.resolve()
    root = args.cache / 'sdk'
    if (root / 'ffmpeg').is_file():
        return root
    archive = args.archive or retrieve(OFFICIAL, args.cache / 'ffmpeg-8.1.1.tar.xz')
    source = root / 'source'
    source.mkdir(parents=True, exist_ok=True)
    checked_call(['tar', '-xf', archive, '--strip-components=1', '-C', source])
    checked_call([source / 'configure', '--disable-autodetect', '--disable-doc', '--disable-debug',
                  '--disable-ffplay', '--cc=' + args.cc, '--enable-version3', '--enable-zlib'], root)
    checked_call(['make', '-j' + str(args.jobs), 'ffmpeg'], root)
    return root


def actor(args, label, source, sdk):
    path = args.cache / 'actors' / label
    image = path / 'registered'
    receipt = path / 'build.json'
    port = source / PORT
    original = ORIGINAL['provider_sources'].get(label)
    core = getattr(args, label + '_core', None) if label in ('before', 'after') else None
    config = {'sdk': str(sdk), 'cc': args.cc, 'provider': label, 'core': str(core) if core else None}
    if image.is_file() and receipt.is_file() and json.loads(receipt.read_text())['configuration'] == config:
        return image
    path.mkdir(parents=True, exist_ok=True)
    source_root = source_tree(sdk)
    client, member = path / 'registered.o', path / 'vsrc_testsrc.o'
    provider, lib = path / 'libvive_testsrc_colors.a', sdk / 'libavfilter/libavfilter.a'
    flags = {'cc': args.cc, 'client': client, 'program': image, 'provider': provider,
             'source': source_root, 'member': member, 'include': path / 'include', 'overlay': path / 'overlay'}
    commands = [checked_call([args.cc, '-std=c11', '-O2', '-I', sdk, '-I', source_root, '-c',
                              port / 'registered.c', '-o', client], sdk)]
    if label != 'stock':
        include = path / 'include'
        include.mkdir(exist_ok=True)
        for name in ('vive_testsrc.h', 'allrgb_adapter.h'):
            shutil.copyfile(port / name, include / name)
        members = ORIGINAL['provider_sources']['joined']['members']
        if original:
            issued = args.cache / 'sources' / label
            runtime = issued / 'core/runtime'
            pixel_format = WIRE['pixel_format']
        else:
            core = core or build_issuer(args.repo, args.cache, REVISIONS[label], args.lake)
            native = core / '.lake/build/bin/nativeC'
            runtime = core / 'runtime'
            issued = path / 'generated'
            env = os.environ | {'VIVE_STDLIB': str(core / 'std')}
            reference = [native, 'reference', port / 'descriptor.vive', 'allrgb_pixel_format']
            value = json.loads(subprocess.check_output(reference, env=env))['result']
            pixel_format = value.to_bytes(8, 'big').lstrip(b'\0').decode('ascii')
            commands.append({'argv': list(map(str, reference)), 'pixel_format': pixel_format})
            for name in members:
                program = port / ('rows.vive' if name in ('allrgb_row', 'allyuv_row') else 'allrgb.vive')
                grants = ['--trust-foreign-module', program] if program.name == 'allrgb.vive' else []
                commands.append(checked_call([native, 'export', program, name, 'vive_' + name, *grants],
                                             env=env, output=issued / (name + '.c')))
        write(include / 'vive_allrgb_format.h',
              f'#define VIVE_ALLRGB_PIXEL_FORMAT AV_PIX_FMT_{pixel_format}\n'.encode())
        objects = []
        for name in members:
            obj = path / (name + '.o')
            commands.append(checked_call([args.cc, '-std=c11', '-O2', '-fPIC', '-I', runtime, '-include',
                                          include / 'vive_testsrc.h', '-c', issued / (name + '.c'), '-o', obj]))
            objects.append(obj)
        commands.append(checked_call(['ar', 'rcs', provider, *objects]))
        overlay = path / 'overlay'
        for name in ('configure', 'libavfilter/vsrc_testsrc.c'):
            write(overlay / name, (source_root / name).read_bytes())
        apply_patch(overlay, port / 'ffmpeg.patch', '--whitespace=nowarn')
        commands.append(checked_call([s.format_map(flags) for s in WIRE['consumer']], sdk))
        lib = path / 'libavfilter.a'
        shutil.copyfile(sdk / 'libavfilter/libavfilter.a', lib)
        commands.append(checked_call(['ar', 'rcs', lib, member]))
    flags['filter'] = lib
    link = [s.format_map(flags) for s in WIRE['link'] if label != 'stock' or s != '{provider}']
    commands.append(checked_call(link, sdk))
    receipt.write_text(json.dumps({'configuration': config, 'commands': commands, 'program_bytes': image.stat().st_size},
                                  indent=2) + '\n')
    return image


def prepare(args, labels):
    with issuer_lock(args.cache / 'products'):
        editions = {label: ORIGINAL['provider_sources'][label]['project'] if label in ORIGINAL['provider_sources']
                    else label if label in ('before', 'after') else 'historical' for label in labels}
        projects = {edition: project(args, edition) for edition in sorted(set(editions.values()))}
        stages = [label for label in labels if label in ORIGINAL['provider_sources']]
        historical_sources(args, stages)
        if args.sources_only:
            return projects
        sdk = stock_sdk(args)
        return {label: actor(args, label, projects[editions[label]], sdk)
                for label in labels}
