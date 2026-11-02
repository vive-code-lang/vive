"""Replay the registered parser and the matched source intervention on an FFmpeg SDK."""
import argparse
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from parser_combine.build import library


def changed(text, before, after):
    assert text.count(before) == 1
    return text.replace(before, after)


def command(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def actors(opts):
    upstream, build, output = opts.source, opts.build, opts.out
    patchdir = output / 'upstream'
    for name in ('configure', 'libavcodec/parser.c'):
        dest = patchdir / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(upstream / name, dest)
    command(['git', 'apply', HERE / 'ffmpeg.patch'], cwd=patchdir,
            env=os.environ | {'GIT_CEILING_DIRECTORIES': str(output)})
    original = (patchdir / 'libavcodec/parser.c').read_text()

    # Apply the same altered framing decision in the native and checked actors.
    mutant = output / 'changed'
    alternate = mutant / 'ports/ffmpeg/parser_combine'
    alternate.mkdir(parents=True, exist_ok=True)
    if not (mutant / 'core').exists():
        (mutant / 'core').symlink_to(PROJECT / 'core', target_is_directory=True)
    for name in ('build.py', 'combine.vive', 'parser_combine_adapter.h', 'parser_combine_vive.h'):
        shutil.copyfile(HERE / name, alternate / name)
    vive = alternate / 'combine.vive'
    if opts.intervention == 'carry':
        before = '  add end index copy\n  call byte_fill'
        after = ('  bytes.load end saved index ?\n  xor end end 1\n  bytes.store saved index end ?\n'
                 '  add end index copy\n  call byte_fill')
        c_before = '        memcpy(&pc->buffer[pc->index], *buf, *buf_size);'
        c_after = c_before + '\n        pc->buffer[pc->index] ^= 1;'
    else:
        before = '  le next size ?\n  set length next\n  return ok'
        after = ('  le next size ?\n  select.lt length 1 next 1 0\n'
                 '  sub length next length\n  return ok')
        c_before = '    /* append to buffer */'
        c_after = ('    if (!pc->index && next > 1) {\n        --*buf_size;\n'
                   '        pc->overread_index = *buf_size;\n    }\n' + c_before)
    vive.write_text(changed(vive.read_text(), before, after))
    spec = importlib.util.spec_from_file_location('changed_parser_build', alternate / 'build.py')
    modified = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(modified)
    os.environ['VIVE_STDLIB'] = str(PROJECT / 'core/std')
    normal_archive = library(output / 'provider', opts.compiler, opts.cc, PROJECT / 'core/runtime')
    changed_archive = modified.library(output / 'changed-provider', opts.compiler, opts.cc, PROJECT / 'core/runtime')
    includes = ['-I', build, '-I', upstream, '-I', upstream / 'libavcodec']
    for role in ('native', 'checked', 'native-changed', 'checked-changed'):
        arm = output / role
        arm.mkdir(exist_ok=True)
        selected = role.startswith('checked')
        archive = changed_archive if role.endswith('-changed') else normal_archive
        src = arm / 'parser.c'
        src.write_text(changed(original, c_before, c_after) if role == 'native-changed' else original)
        obj = arm / 'parser.o'
        command([opts.cc, '-std=c17', '-O3', '-fPIC', '-DHAVE_AV_CONFIG_H', *includes,
                 '-I', archive.parent, '-DCONFIG_LIBVIVE_PARSER_COMBINE=' + str(int(selected)),
                 '-c', src, '-o', obj])
        libraries = [obj, build / 'libavcodec/libavcodec.a', *([archive] if selected else []),
                     build / 'libswresample/libswresample.a', build / 'libavutil/libavutil.a',
                     '-lm', '-pthread', '-lz', '-latomic', *opts.extra_lib]
        command([opts.cc, '-O2', *includes, '-DOBSERVE', HERE / 'registered.c',
                 '-Wl,--wrap=ff_combine_frame', '-Wl,--wrap=av_fast_realloc',
                 *libraries, '-o', arm / 'registered'])
        if not role.endswith('-changed'):
            command([opts.cc, '-O2', *includes, HERE / 'boundaries.c', *libraries, '-o', arm / 'boundaries'])
    return output


def replay(opts):
    output = actors(opts)
    original = command([output / 'native/boundaries'], capture_output=True).stdout
    assert original == command([output / 'checked/boundaries'], capture_output=True).stdout
    (output / 'boundaries.txt').write_bytes(original)
    rows = []
    for value in opts.fixture:
        codec, path = value.split('=', 1)
        size = Path(path).stat().st_size
        for case, chunk, limit in [('whole', 1 << 30, min(size, 131072)),
                                    ('fragments', 0, min(size, 131072)),
                                    ('truncated', 7, min(size - 1, 3149))]:
            results = []
            for name in ('native', 'checked', 'native-changed', 'checked-changed'):
                folder = output / name / codec / case
                folder.mkdir(parents=True, exist_ok=True)
                payload = folder / 'output.bin'
                run = command([output / name / 'registered', codec, path, str(chunk), str(limit),
                               '1', '0', payload], capture_output=True,
                              env=os.environ | {'COMBINE_TRACE': '1'})
                with gzip.open(folder / 'trace.gz', 'wb') as record:
                    record.write(run.stdout)
                results.append((run.stdout, payload.read_bytes()))
            native, checked, altered_c, altered_vive = results
            assert native == checked and altered_c == altered_vive, (codec, case)
            rows.append(dict(codec=codec, case=case, bytes=len(native[1]),
                             summary=native[0].splitlines()[-1].decode(),
                             changed_payload=native[1] != altered_c[1]))
    (output / 'registered.json').write_text(json.dumps(rows, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('source', 'build', 'compiler', 'out'):
        parser.add_argument('--' + arg, required=True, type=lambda p: Path(p).resolve())
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--intervention', choices=('carry', 'borrow'), default='carry')
    parser.add_argument('--fixture', required=True, action='append', metavar='CODEC=FILE')
    parser.add_argument('--extra-lib', action='append', default=[])
    replay(parser.parse_args())
