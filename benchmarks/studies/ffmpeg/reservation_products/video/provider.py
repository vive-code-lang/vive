#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compile the archived checked operations with one of the two public Core issuers."""
import argparse
import importlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def module_name(package):
    names = {'dnxhd': 'dnxhd', 'fourxm': 'fourxm', 'v210': 'v210', 'vp6_header': 'vp6',
             'vp6_models': 'vp6.models', 'vp56_vector': 'vp56.vector', 'vp56_resize': 'vp56.resize',
             'filter_stack': 'avfilter.stack', 'filter_tile': 'avfilter.tile', 'filter_untile': 'avfilter.untile',
             'parser_combine': 'parser_combine', 'vp9_parser': 'vp9.parser'}
    return names.get(package, 'prores.' + package)


def h264(project, out, compiler, runtime, cc):
    from avutil.local_exports import embed_exports
    port = project / 'ports/ffmpeg/h264_deblock'
    out.mkdir(parents=True, exist_ok=True)
    header = 'h264_deblock_vive.h'
    adapter = out / 'h264_deblock_adapter.h'
    shutil.copyfile(port / header, out / header)
    shutil.copyfile(port / adapter.name, adapter)
    roots = ('h264_deblock_edge', 'h264_deblock_motion')
    groups = [(port / 'edge.vive', roots[:1], ()), (port / 'motion.vive', roots[1:], ())]
    embed_exports(adapter, compiler, runtime, 'VIVE_H264_DEBLOCK_BODY', header, groups,
                  value_roots=roots)
    # The capsule retained this geometry export as C. Both policies share it.
    obj = out / 'h264_deblock_fast_plan.o'
    subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', project / 'core/runtime', '-include', out / header, '-c',
                    port / 'h264_deblock_fast_plan.c', '-o', obj], check=True)
    archive = out / 'libvive_h264_deblock.a'
    subprocess.run(['ar', 'rcs', archive, obj], check=True)
    return archive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('arm', choices=('before', 'after'))
    parser.add_argument('native', type=Path)
    parser.add_argument('sdk', type=Path)
    parser.add_argument('cc')
    parser.add_argument('packages', nargs='+')
    parser.add_argument('--external-parsers', action='store_true')
    parser.add_argument('--external-vp6', action='store_true')
    args = parser.parse_args()
    dest = args.output.resolve()
    project = dest / 'project'
    shutil.copytree(args.source, project, dirs_exist_ok=True)
    port = project / 'ports/ffmpeg'
    shutil.copytree(HERE / 'support', port, dirs_exist_ok=True)
    if args.arm == 'after':
        for unit in project.rglob('*.vive'):
            unit.write_bytes(unit.read_bytes().replace(b'import storage\n', b''))
    native = args.native.resolve()
    wrapper = dest / 'nativeC'
    wrapper.write_text('#!/usr/bin/env python3\nimport os,sys\nexe=' + repr(str(native)) +
                       '\nos.execv(exe, [exe, *[a for a in sys.argv[1:] if a != "--inline-private"]])\n')
    wrapper.chmod(0o755)
    os.environ['VIVE_STDLIB'] = str(project / 'core/std')
    sys.path.insert(0, str(port))
    (project / 'core').mkdir(exist_ok=True)
    os.chdir(project / 'core')
    libraries = []
    for package in args.packages:
        target = dest / package
        if package == 'h264_deblock':
            library = h264(project, target, wrapper, args.sdk.resolve() / 'runtime', args.cc)
        else:
            module = importlib.import_module(module_name(package) + '.build')
            if package in ('parser', 'vp9_parser'):
                library = module.library(target, args.sdk.resolve(), wrapper, args.cc,
                                         local_exports=not args.external_parsers)
            elif package in ('vp6_header', 'vp6_models', 'vp56_resize'):
                library = module.library(target, wrapper, args.cc, args.sdk.resolve() / 'runtime',
                                         local=not args.external_vp6)
            elif package in ('dnxhd', 'fourxm'):
                library = module.library(target, args.sdk.resolve(), wrapper, args.cc)
            else:
                library = module.library(target, wrapper, args.cc, args.sdk.resolve() / 'runtime')
        libraries.append(str(Path(library).resolve()))
    (dest / 'libraries.json').write_text(json.dumps(libraries, indent=2) + '\n')


if __name__ == '__main__':
    main()
