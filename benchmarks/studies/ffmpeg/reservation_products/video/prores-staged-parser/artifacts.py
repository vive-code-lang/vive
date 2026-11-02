#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Reissue staged and ordinary parser sources and compare their registered code and retained packets."""
import argparse
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VIDEO = HERE.parent
FFMPEG = VIDEO.parents[1]
sys.path[:0] = [str(VIDEO), str(FFMPEG), str(FFMPEG / 'video'), str(FFMPEG.parents[2])]
from benchmarks.tokenizer import load_tokenizer, python_command, select_environment
from host import activity, host, idle_enough, ticks
from original_artifacts import extent
from run import execute

EXPORTS = {'prores': 'prores_frame_fields', 'vp9': 'vp9_frame_class'}


def tokens(source):
    tokenizer = load_tokenizer()
    encodings = {name: tokenizer.get_encoding(name) for name in ('o200k_base', 'cl100k_base')}
    values = {}
    for codec, proc in EXPORTS.items():
        text = (source / 'ports/ffmpeg' / codec / 'parser/frame.vive').read_text()
        begin = text.index('proc ' + proc + ' in ')
        end = text.index('\nend\n', begin) + 5
        body = text[begin:end]
        values[codec] = {'source_bytes': len(body.encode()),
                         **{name: len(e.encode_ordinary(body)) for name, e in encodings.items()}}
    return values


def emit_original(source, native, output, local):
    sys.path.insert(0, str(source / 'ports/ffmpeg'))
    from prores.parser.build import library as prores
    from vp9.parser.build import library as vp9
    os.environ['VIVE_STDLIB'] = str(source / 'core/std')
    os.chdir(source / 'core')
    for codec, library in [('prores', prores), ('vp9', vp9)]:
        library(output / codec, source / 'core', native, 'clang-18', local_exports=local)


def code(directory, codec):
    name = EXPORTS[codec]
    unit = directory / (name + '.c')
    archive, = directory.glob('*.a')
    return {'c_bytes': unit.stat().st_size, 'archive_bytes': archive.stat().st_size,
            **extent(unit.with_suffix('.o'), 'vive_' + name)}


def compare(left, right):
    files = sorted(p.relative_to(left) for p in left.rglob('*') if p.is_file())
    if set(files) != {p.relative_to(right) for p in right.rglob('*') if p.is_file()}:
        raise ValueError('The two parser spellings produced different artifact names')
    same = [p for p in files if (left / p).read_bytes() == (right / p).read_bytes()]
    return {'identical': list(map(str, same)), 'different': [str(p) for p in files if p not in same]}


def text_section(object_file, dest):
    subprocess.run(['objcopy', '-j', '.text', '-O', 'binary', object_file, dest], check=True)
    return dest.read_bytes()


def original_registered(raw, directory, generated, metadata, rounds):
    kit = raw / 'kit/official'
    accepted = raw / 'accepted/official'
    recipes = json.loads((kit / 'recipes.json').read_text())
    provider = directory / 'provider'
    for codec in EXPORTS:
        shutil.copytree(generated['staged', 'local', codec], provider, dirs_exist_ok=True)
    crossed = directory / 'public-body'
    shutil.copytree(provider, crossed)
    shutil.copyfile(raw / 'card/issued/checked.h', crossed / 'prores_parser_adapter_exports/checked.h')
    publiclib = directory / 'lib'
    publiclib.mkdir()
    for archive in [*(kit / 'build').glob('lib*/lib*.a'), *provider.glob('*.a')]:
        (publiclib / archive.name).symlink_to(archive)
    def expand(words, include):
        return [x.replace('@provider@', str(include)).replace('@publiclibs@', str(publiclib))
                 .replace('@include@', str(kit / 'include')) for x in words]
    objects = {}
    measures = {}
    for codec in EXPORTS:
        policies = {'ordinary': generated['ordinary', 'local', codec], 'staged': provider}
        if codec == 'prores':
            policies['public-body'] = crossed
        for name, includes in policies.items():
            obj = directory / (codec + '-' + name + '.o')
            command = expand(recipes[codec]['compile'], includes)
            for option, path in [('-o', obj), ('-MT', obj), ('-MF', obj.with_suffix('.d'))]:
                command[command.index(option) + 1] = str(path)
            subprocess.run(command, cwd=kit / 'build', check=True)
            saved = accepted / ('public-body.o' if name == 'public-body' else
                                codec + ('-previous.o' if name == 'ordinary' else '-selected.o'))
            if obj.read_bytes() != saved.read_bytes():
                raise ValueError(f'{codec}/{name} failed to reissue the original object')
            text = text_section(obj, obj.with_suffix('.text'))
            if name == 'public-body' and text != (accepted / 'original-public.text').read_bytes():
                raise ValueError('Substituting the public body changed the archived public instructions')
            measures[codec + '/' + name] = {'object_bytes': obj.stat().st_size, 'text_bytes': len(text),
                                           'same_as_original_object': True}
            if codec == 'prores':
                objects[name] = obj
    programs = {}
    records = raw / 'card/reference/records/official'
    event_names = json.loads((raw / 'card/events/manifest.json').read_text())
    for name, obj in objects.items():
        exe = directory / ('client-' + name)
        subprocess.run(['clang-18', '-O2', HERE / 'registered.c', obj,
                        *expand(recipes['client'], provider), '-o', exe], cwd=kit / 'build', check=True)
        for event in event_names:
            out = directory / 'trial.records'
            subprocess.run([exe, 'record', raw / 'card/events' / (event + '.bin'), out, '-'],
                           stdout=subprocess.DEVNULL, check=True)
            if out.read_bytes() != (records / (event + '.records')).read_bytes():
                raise ValueError(f'{name}/{event} differed from the original parser observations')
        programs[name] = exe
    pairs = []
    if rounds:
        tape = raw / 'card/events/real.bin'
        output = directory / 'clock.txt'
        for seed in (8911, 31891):
            order = ['staged', 'public-body']
            random.Random(seed).shuffle(order)
            groups = []
            accepted_groups = 0
            while accepted_groups < rounds:
                order.reverse()
                before = ticks(metadata['siblings'])
                samples = {}
                states = set()
                for role in order:
                    result = execute([programs[role], 'clock', tape, '1024', '-'], output)
                    calls, state, elapsed = map(int, output.read_text().split())
                    states.add((calls, state))
                    samples[role] = {**result, 'calls': calls, 'state': state, 'operation_ns': elapsed}
                if len(states) != 1:
                    raise ValueError('Substituted parser clock differed on the returned state')
                siblings = activity(before, ticks(metadata['siblings']))
                admitted = idle_enough(siblings, .90)
                groups.append({'order': order.copy(), 'samples': samples, 'siblings': siblings, 'accepted': admitted})
                accepted_groups += int(admitted)
            pairs.append({'seed': seed, 'groups': groups})
    return {'objects': measures, 'histories_per_arm': len(event_names), 'width_cohorts': pairs}


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'emit-original':
        emit_original(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]), sys.argv[5] == 'local')
        return
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources', type=Path, required=True, help='prepared reservation-products source root')
    p.add_argument('--cache', type=Path, required=True)
    p.add_argument('--before-core', type=Path, required=True)
    p.add_argument('--after-core', type=Path, required=True)
    p.add_argument('--original-capsule', type=Path, help='original R53 capsule raw directory')
    p.add_argument('--tokenizer-env', type=Path, default=os.environ.get('VIVE_BENCH_TOKEN_ENV'),
                   help='environment containing tiktoken')
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--rounds', type=int, default=8)
    p.add_argument('--artifacts', type=Path, required=True)
    args = p.parse_args()
    select_environment(args.tokenizer_env)
    metadata = host(args.cpu, 'clang-18')
    os.sched_setaffinity(0, {args.cpu})
    roots = args.sources.resolve() / 'reservation-products/prores-staged-parser'
    spellings = {'ordinary': roots / 'previous', 'staged': roots / 'port'}
    report = {'host': metadata, 'tokens': {n: tokens(s) for n, s in spellings.items()}, 'issuers': {}}
    clients = args.cache.resolve() / 'historical/reservation-products/prores-staged-parser'
    histories = {n: subprocess.check_output([clients / n / 'retained']) for n in ('stock','previous','before','after')}
    if len(set(histories.values())) != 1 or not next(iter(histories.values())).endswith(b'drops 33\n'):
        raise ValueError('The four registered parsers disagreed on the retained packet histories')
    report['retained_packets'] = next(iter(histories.values())).decode().splitlines()[-1]
    with tempfile.TemporaryDirectory(prefix='prores-staged-artifacts-') as temp:
        work = Path(temp)
        issuers = {'before': args.before_core.resolve(), 'after': args.after_core.resolve()}
        raw = args.original_capsule.resolve() if args.original_capsule else None
        if raw:
            issuers['archived-private'] = raw / 'project/core'
        for issuer, sdk in issuers.items():
            generated = {}
            extents = {}
            for spelling, source in spellings.items():
                for policy in ('external', 'local'):
                    output = work / issuer / spelling / policy
                    if issuer == 'archived-private':
                        project = raw / ('project' if spelling == 'staged' else 'unstaged/project')
                        subprocess.run([*python_command(), __file__, 'emit-original', project, raw / 'nativeC',
                                        output, policy], check=True)
                    else:
                        subprocess.run([*python_command(), VIDEO / 'provider.py', source, output, issuer,
                                        sdk / '.lake/build/bin/nativeC', sdk, 'clang-18', 'parser', 'vp9_parser',
                                        *(['--external-parsers'] if policy == 'external' else [])], check=True)
                    for codec in EXPORTS:
                        directory = output / (codec if issuer == 'archived-private' else
                                              'parser' if codec == 'prores' else 'vp9_parser')
                        generated[spelling, policy, codec] = directory
                        extents['/'.join((spelling,policy,codec))] = code(directory, codec)
            comparisons = {codec + '/' + policy: compare(generated['ordinary',policy,codec],
                                                         generated['staged',policy,codec])
                           for codec in EXPORTS for policy in ('external','local')}
            report['issuers'][issuer] = {'extents': extents, 'spellings': comparisons}
            if issuer == 'archived-private':
                target = work / 'original-registration'
                target.mkdir()
                report['original_registration'] = original_registered(raw, target, generated, metadata, args.rounds)
    args.artifacts.mkdir(parents=True, exist_ok=True)
    (args.artifacts / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
