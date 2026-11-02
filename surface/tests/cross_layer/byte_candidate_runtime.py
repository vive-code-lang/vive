#!/usr/bin/env python3
"""Qualify explicit candidate byte profiles without enabling normal tools."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.retained_evidence.core_source import matches_fixture
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE, SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.cross_layer.processes import run_process

FAMILY = ROOT / 'surface/tests/libraries/borrowed-bytes'
HERE = FAMILY / 'admission'
REFERENCE = FAMILY / 'av1/Reference.lean'
OBSERVER = FAMILY / 'window-outcomes/observer.c'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--candidate-freeze', required=True)
    parser.add_argument('--identity-freeze', required=True)
    parser.add_argument('--runtime-freeze', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    lake, out = args.lake.absolute(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    core = ROOT / 'core/.lake/build/bin'
    paths = ['core', 'surface/compiler', 'surface/tools', 'surface/tests/cross_layer', str(FAMILY.relative_to(ROOT))]

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    pin, built = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)

    def unchanged():
        assert git('rev-parse', 'HEAD') == pin and not git('status', '--porcelain', '--', *paths)

    unchanged()
    assert DEFAULT_SOURCE_PROFILE is SourceProfile.CONTROL
    assert not git('diff', built, pin, '--', 'core')
    freezes = {}
    for revision, names in ((args.candidate_freeze, ['candidate.json']),
            (args.identity_freeze, ['candidate-corrections.json', 'resource-identity.json',
                                   'resource-identity.vive', 'resource-identity-provider.vive']),
            (args.runtime_freeze, ['candidate-runtime.json'])):
        revision = git('rev-parse', revision)
        for name in names:
            path = HERE / name
            captured = subprocess.check_output(
                ['git', 'show', revision + ':' + str(path.relative_to(ROOT))], cwd=ROOT)
            assert matches_fixture(path, captured)
            freezes[name] = revision
    candidate = json.loads((HERE / 'candidate.json').read_text())
    correction = json.loads((HERE / 'candidate-corrections.json').read_text())
    runtime = json.loads((HERE / 'candidate-runtime.json').read_text())
    identity = json.loads((HERE / 'resource-identity.json').read_text())
    data = dict(status='running', route='private-source-byte-profile-v1', source_revision=pin,
        core_tools_built_from=built, freezes=freezes, source_dirty=False, normal_byte_admission=False,
        commands=[], providers=[], artifacts=[], refusals=[], legacy=[], observations=[],
        core_admissions=0, reference_observations=0, native_observations=0)

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temp = out / 'report.tmp'
        temp.write_text(json.dumps(data, indent=2) + '\n')
        temp.replace(out / 'report.json')

    def run(label, argv, *, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180, env={**os.environ,
                'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            data['commands'].append(dict(label=label, argv=[norm(v) for v in argv], cwd=norm(cwd),
                outcome='timeout', stdout=norm(error.output or ''), stderr=norm(error.stderr or '')))
            save()
            raise
        data['commands'].append(dict(label=label, argv=[norm(v) for v in argv], cwd=norm(cwd),
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == 0 and not result.stderr, (label, result.stdout, result.stderr)
        return result.stdout

    def admit(label, program):
        run(label + '-check', [core / 'vive', 'check', program])
        data['core_admissions'] += 1

    def execute(label, program, rows, outputs):
        directory = program.parent
        cases = directory / 'cases.json'
        cases.write_text(json.dumps([dict(bytes=list(bytes.fromhex(r['hex'])), inputs=r['inputs'],
            ok=r['ok'], words=r['words']) for r in rows]) + '\n')
        observed = json.loads(run(label + '-reference',
            [lake, 'env', 'lean', '--run', REFERENCE, program, 'surface_export', cases], cwd=ROOT / 'core'))
        assert observed == dict(cases=len(rows), accepted=sum(r['ok'] for r in rows),
            refused=sum(not r['ok'] for r in rows), unchanged_memory=len(rows), allocations=0)
        data['observations'].append(dict(subject=label, receiver='reference', observed=observed))
        data['reference_observations'] += len(rows)
        generated = directory / 'generated.c'
        generated.write_text(run(label + '-export', [core / 'nativeC', 'export', program, 'surface_export', 'vive_window']))
        for mode, flags in MODES.items():
            binary = directory / mode
            run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                '-DOUTPUT_WORDS=' + str(outputs), '-I', ROOT / 'core/runtime', generated, OBSERVER, '-o', binary])
            for placement in ('left', 'right'):
                for row in rows:
                    actual = json.loads(run(label + '-' + mode + '-' + placement + '-' + row['id'],
                        [binary, row['hex'], *map(str, row['inputs']), placement]))
                    assert actual == dict(ok=row['ok'], words=row['words']), (label, row, actual)
                    data['observations'].append(dict(subject=label, receiver='native', mode=mode,
                        placement=placement, case=row['id'], observed=actual))
                    data['native_observations'] += 1
        save()

    save()
    try:
        run('clang-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        providers = {}
        provider_paths = {**{name: ROOT / path for name, path in candidate['providers'].items()},
            'resource-identity': HERE / identity['provider'], 'av1': ROOT / 'ports/ffmpeg/av1_obu/header.vive'}
        for name, path in provider_paths.items():
            admit(name + '-provider', path)
            interface = json.loads(run(name + '-query', [core / 'declarations', path]))
            providers[name] = path, interface
            data['providers'].append(dict(name=name, source=path.read_text(), interface=interface))

        def library(name, directory, *, legacy=False):
            path, interface = providers[name]
            return CoreLibrary(path, interface, directory, experimental_word_outcomes=True,
                               source_byte_bindings=not legacy, experimental_byte_views=legacy)

        for row in candidate['accepted']:
            unchanged()
            files = correction['files'] if row['id'] == correction['case'] else row['files']
            directory = out / row['id']
            directory.mkdir()
            for name, text in files.items():
                path = directory / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            provider = library(row['provider'], directory) if row['provider'] else None
            checked = load(directory / candidate['entry_file'], provider, source_profile=SourceProfile.READONLY_BYTES)
            api = checked.api(row['entry'])
            assert api['profile'] == row['profile']
            for strategy in ('inline', 'shared'):
                for storage in ('ordinary', 'temporary', 'lazy'):
                    label = row['id'] + '-' + strategy + '-' + storage
                    product_dir = directory / (strategy + '-' + storage)
                    product_dir.mkdir()
                    # Anchor the actual emitter at its final output directory.
                    # Never repair or rewrite generated Core after emission.
                    emission_provider = library(row['provider'], product_dir) if row['provider'] else None
                    emission = load(directory / candidate['entry_file'], emission_provider,
                                    source_profile=SourceProfile.READONLY_BYTES)
                    assert emission.api(row['entry']) == api
                    options = dict(temporary_outputs=storage != 'ordinary', lazy_locals=storage == 'lazy')
                    text, mapping = (Emitter(emission, **options).program_export(row['entry']) if strategy == 'inline'
                                     else emit_shared(emission, row['entry'], **options))
                    program = product_dir / 'program.vive'
                    program.write_text(text)
                    data['artifacts'].append(dict(subject=label, files=files, api=api, core=norm(text), mapping=mapping))
                    admit(label, program)
                    if row['runtime']:
                        rows = candidate['unused_root_cases'] if row['runtime'] == 'unused-root' else runtime['cases'][row['runtime']]
                        execute(label, program, rows, 1 if row['runtime'] == 'unused-root' else 2)
        for row in candidate['rejected']:
            directory = out / ('refused-' + row['id'])
            directory.mkdir()
            source = directory / 'source.vive'
            source.write_text(row['source'])
            provider = library(row['provider'], directory) if row['provider'] else None
            try:
                load(source, provider, source_profile=SourceProfile.READONLY_BYTES)
                raise AssertionError('unexpected Source admission: ' + row['id'])
            except Diagnostic as error:
                assert error.code == row['diagnostic']
                data['refusals'].append(dict(id=row['id'], source=row['source'], diagnostic=error.record()))

        # Candidate selection must preserve established internal products exactly.
        legacy_cases = [('av1', FAMILY / 'av1/program.vive', ['header', 'via', 'window', 'ignore', 'repeated']),
                        ('window-outcome-provider', FAMILY / 'window-outcomes/source.vive', ['run', 'ignore']),
                        ('resource-identity', HERE / identity['source'], ['run'])]
        for name, source_path, entries in legacy_cases:
            directory = out / ('legacy-' + name)
            directory.mkdir()
            legacy = Checked(source_path.read_text(), library(name, directory, legacy=name != 'resource-identity'))
            selected = Checked(source_path.read_text(), library(name, directory), source_profile=SourceProfile.READONLY_BYTES)
            if name == 'resource-identity':
                assert selected.api() == legacy.api() and selected.api()['fingerprint'] == identity['expected_fingerprint']
            for entry in entries:
                for strategy in ('inline', 'shared'):
                    for storage in ('ordinary', 'temporary', 'lazy'):
                        options = dict(temporary_outputs=storage != 'ordinary', lazy_locals=storage == 'lazy')
                        def emit(checked):
                            return (Emitter(checked, **options).program_export(entry) if strategy == 'inline'
                                    else emit_shared(checked, entry, **options))
                        text, mapping = emit(selected)
                        assert (text, mapping) == emit(legacy)
                        label = name + '-' + entry + '-' + strategy + '-' + storage
                        program = directory / (entry + '-' + strategy + '-' + storage + '.vive')
                        program.write_text(text)
                        admit('legacy-' + label, program)
                        data['legacy'].append(dict(subject=label, source=source_path.read_text(), core=norm(text),
                            mapping=mapping, candidate_api=selected.api(entry), control_api=legacy.api(entry)))
        unchanged()
        assert len(data['artifacts']) == 48 and len(data['refusals']) == 15 and len(data['legacy']) == 48
        assert data['core_admissions'] == 99
        assert data['reference_observations'] == runtime['expected_reference_observations'] == 216
        assert data['native_observations'] == runtime['expected_native_observations'] == 1296
        data['status'] = 'passed'
        save()
        print('PASS: private candidate;48 new artifacts/48 exact legacy products;216 Reference/1296 native;normal defaults closed')
    except BaseException:
        data['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
