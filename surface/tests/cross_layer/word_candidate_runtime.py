#!/usr/bin/env python3
"""Actual normal Source-to-Core-to-Reference/native replay of frozen controls."""
from importlib import import_module
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.retained_evidence.core_source import for_replay
support = import_module('surface.tests.libraries.multi-output.admission.candidate_run')
inputs = import_module('surface.tests.libraries.multi-output.admission.normal_runtime_inputs')
controls = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


class RuntimeRun(support.CandidateRun):
    """Append receipts during work; write the large full report only at boundaries."""
    def save(self, stage, label=''):
        cursor = getattr(self, '_command_cursor', 0)
        with (self.out / 'commands.jsonl').open('a') as stream:
            for row in self.data['commands'][cursor:]:
                stream.write(json.dumps(row) + '\n')
        self._command_cursor = len(self.data['commands'])
        if stage in ('starting', 'complete', 'failed'):
            temporary = self.out / 'report.tmp'
            temporary.write_text(json.dumps(self.data, separators=(',', ':')) + '\n')
            temporary.replace(self.out / 'report.json')
        summary = {k: v for k, v in self.data.items() if k not in ('commands', 'cases', 'artifacts', 'providers', 'runs', 'scope')}
        summary.update(stage=stage, last_label=label, commands=len(self.data['commands']),
                       subjects=len(self.data['artifacts']))
        temporary = self.out / 'progress.tmp'
        temporary.write_text(json.dumps(summary, indent=2) + '\n')
        temporary.replace(self.out / 'progress.json')

    def append(self, section, row):
        self.data[section].append(row)
        with (self.out / (section + '.jsonl')).open('a') as stream:
            stream.write(json.dumps(row) + '\n')


def main():
    with RuntimeRun('normal-word-complete-runtime-v1', __doc__) as run:
        families = inputs.families()
        planned = inputs.dimensions(families)
        assert planned == dict(families=176, artifacts=916, reference=13696, native=41088)
        data = run.data
        data.update(fault_diagnostic=controls.FAULT_DIAGNOSTIC, providers=[], runs=[], reference_observations=0, native_observations=0,
                    core_admissions=0, source_emissions=0, manual_controls=0, deferred_wide_literals=576,
                    planned=planned, reference_chunk_subjects=8, native_projection=['inputs', 'ok', 'words'])
        run.run('compiler-version', ['clang-18', '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        subjects = []
        for family in families:
            name = family['id']
            directory = run.out / name
            directory.mkdir()
            family = dict(family, provider=for_replay(family['provider']), manual=for_replay(family['manual']),
                          dependencies={path: for_replay(text) for path, text in family['dependencies'].items()})
            for path, text in family['dependencies'].items():
                (directory / path).write_text(text)
            source, provider = directory / 'source.vive', directory / 'provider.vive'
            source.write_text(family['source'])
            provider.write_text(family['provider'])
            run.run(name + '-provider-check', [support.CORE / 'vive', 'check', provider])
            data['core_admissions'] += 1
            interface = json.loads(run.run(name + '-declarations', [support.CORE / 'declarations', provider]))
            checked = run.cli(name + '-check', ['check'], source, provider)
            assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
            run.append('providers', dict(family=name, profile=family['profile'], freeze=family['freeze'],
                source=family['source'], program=family['provider'], dependencies=family['dependencies'], interface=interface))
            entries = list(dict.fromkeys(c['entry'] for c in family['cases']))
            for entry in entries:
                cases = [c for c in family['cases'] if c['entry'] == entry]
                width = 1 if entry == 'ignore' else family['width']
                arity = len(cases[0]['inputs'])
                api = run.cli(name + '-' + entry + '-api', ['api'], source, provider, ['--entry', entry])
                for calls in ('inline', 'shared'):
                    subject = name + '-' + calls + '-' + entry
                    place = directory / (calls + '-' + entry)
                    place.mkdir()
                    program, mapping = place / 'program.vive', place / 'program.map.json'
                    empty = run.cli(subject + '-emit', ['emit-core-export'], source, provider,
                        ['--entry', entry, '--calls', calls, '--output', program, '--map', mapping], json_reply=False)
                    assert empty == '' and mapping.is_file()
                    maps = json.loads(mapping.read_text())
                    assert maps
                    run.run(subject + '-Core-check', [support.CORE / 'vive', 'check', program])
                    data['core_admissions'] += 1
                    data['source_emissions'] += 1
                    record = dict(subject=subject, family=name, profile=family['profile'], calls=calls, entry=entry,
                        procedure='surface_export', path=run.norm(program), provider=run.norm(provider), inputs=arity,
                        outputs=width, cases=cases, program=program.read_text(), api=api, mappings=maps,
                        observer=controls.native_observer(arity, width))
                    run.append('artifacts', record)
                    subjects.append((record, program, family))
            if family['manual']:
                place = directory / 'manual'
                place.mkdir()
                program = place / 'program.vive'
                program.write_text(family['manual'])
                cases = [c for c in family['cases'] if c['entry'] == 'run']
                arity = len(cases[0]['inputs'])
                subject = name + '-manual'
                run.run(subject + '-Core-check', [support.CORE / 'vive', 'check', program])
                data['core_admissions'] += 1
                data['manual_controls'] += 1
                record = dict(subject=subject, family=name, profile=family['profile'], calls='manual', entry='run',
                    procedure='observe', path=run.norm(program), provider=run.norm(provider), inputs=arity,
                    outputs=family['width'], cases=cases, program=program.read_text(), api=None, mappings=None,
                    observer=controls.native_observer(arity, family['width']))
                run.append('artifacts', record)
                subjects.append((record, program, family))
        assert len(subjects) == 916 and data['source_emissions'] == 750 and data['manual_controls'] == 166
        assert data['core_admissions'] == 1092
        for offset in range(0, len(subjects), 8):
            chunk = subjects[offset:offset + 8]
            manifest = run.out / ('reference-' + str(offset // 8) + '.json')
            manifest.write_text(json.dumps([dict(subject=s['subject'], path=str(p), entry=s['procedure'],
                cases=[c['inputs'] for c in s['cases']]) for s, p, _ in chunk], indent=2) + '\n')
            rows = [json.loads(line) for line in run.run('reference-' + str(offset // 8),
                [run.lake, 'env', 'lean', '--run', ROOT / 'surface/tests/cross_layer/WordFaultReference.lean', manifest],
                cwd=ROOT / 'core').splitlines()]
            assert [r['subject'] for r in rows] == [s['subject'] for s, _, _ in chunk]
            for (subject, _, family), row in zip(chunk, rows):
                controls.validate_fault_sites(family, row['fault_sites'], subject['provider'])
                answers = [controls.reference_answer(c, subject['provider'], row['fault_sites']) for c in subject['cases']]
                assert row['observed'] == answers, (subject['subject'], row)
                run.append('runs', dict(subject=subject['subject'], receiver='reference',
                                       fault_sites=row['fault_sites'], observed=row['observed']))
                data['reference_observations'] += len(row['observed'])
                run.save('reference', subject['subject'])
        for subject, program, _ in subjects:
            name, place = subject['subject'], program.parent
            generated = run.run(name + '-export', [support.CORE / 'nativeC', 'export', program,
                subject['procedure'], 'vive_arguments'], c_output=True)
            (place / 'generated.c').write_text(generated)
            (place / 'observer.c').write_text(subject['observer'])
            tape = ''.join(' '.join(map(str, c['inputs'])) + '\n' for c in subject['cases'])
            answers = [{k: c[k] for k in ('inputs', 'ok', 'words')} for c in subject['cases']]
            for mode, flags in MODES.items():
                binary = place / mode
                run.run(name + '-' + mode + '-build', ['clang-18', '-std=c11', *flags, '-I', ROOT / 'core/runtime',
                    place / 'generated.c', place / 'observer.c', '-o', binary])
                rows = [json.loads(line) for line in run.run(name + '-' + mode, [binary, '--batch'], stdin=tape).splitlines()]
                assert rows == answers and all(set(r) == {'inputs', 'ok', 'words'} for r in rows), (name, mode, rows)
                run.append('runs', dict(subject=name, receiver='native', mode=mode, observed=rows))
                data['native_observations'] += len(rows)
                run.save('native', name + '-' + mode)
        assert data['reference_observations'] == 13696 and data['native_observations'] == 41088
        assert len(data['commands']) == 9098 and len(data['runs']) == 3664
    print('PASS:916 artifacts,13696 Reference/41088 native observations through normal Source tools')


if __name__ == '__main__':
    main()
