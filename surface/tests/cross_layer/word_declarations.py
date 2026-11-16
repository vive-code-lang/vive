#!/usr/bin/env python3
"""Execute the frozen declaration contract through actual Core and Source tools."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from surface.tests.retained_evidence.core_source import for_replay
from surface.tests.cross_layer.processes import run_process

HERE = ROOT / 'surface/tests/libraries/multi-output/admission'
CORE = ROOT / 'core'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    lake, out = args.lake.absolute(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    pin, built = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    guarded = ['core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)),
               str(Path(__file__).relative_to(ROOT)), 'surface/tests/cross_layer/processes.py']
    assert not git('status', '--porcelain', '--', *guarded) and not git('diff', built, pin, '--', 'core')
    corpus = json.loads((HERE / 'declarations.json').read_text())
    data = dict(status='running', route='internal-word-declaration-acceptance-v1', source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built, source_dirty=False, oracle_freeze='e18e9f34', normal_admission=False,
        commands=[], cases=[], emissions=[], core_admissions=0, actual_queries=0,
        internal_acceptances=0, internal_refusals=0, normal_cli_refusals=0, emitted_admissions=0,
        scope='Declaration/visibility/refusal acceptance only. No Source runtime execution, native proof, normal admission, performance or deployment claim.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save(stage, label=''):
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(data, indent=2) + '\n')
        temporary.replace(out / 'report.json')
        summary = {k: v for k, v in data.items() if k not in ('commands', 'cases', 'emissions', 'scope')}
        summary.update(stage=stage, last_label=label, command_count=len(data['commands']))
        temporary = out / 'progress.tmp'
        temporary.write_text(json.dumps(summary, indent=2) + '\n')
        temporary.replace(out / 'progress.json')

    def run(label, argv, *, code=0, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180, env=os.environ.copy())
        except subprocess.TimeoutExpired as error:
            data['commands'].append(dict(label=label, argv=[norm(a) for a in argv], outcome='timeout',
                partial_stdout=norm(error.stdout or ''), partial_stderr=norm(error.stderr or '')))
            save('timeout', label)
            raise
        data['commands'].append(dict(label=label, argv=[norm(a) for a in argv], cwd=norm(cwd),
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save('command', label)
        assert result.returncode == code, (label, result.stdout, result.stderr)
        return result

    def absent(program):
        paths = [program, program.with_suffix('.map.json')]
        assert not any(p.exists() for p in paths)
        return [norm(p) for p in paths]

    save('starting')
    try:
        run('python-version', [sys.executable, '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        for case in corpus['cases']:
            name = case['id']
            directory = out / name
            directory.mkdir()
            provider, source = directory / 'provider.vive', directory / 'source.vive'
            case = dict(case, provider=for_replay(case['provider']))
            provider.write_text(case['provider'])
            source.write_text(case['source'])
            result = run(name+'-provider-check', [CORE/'.lake/build/bin/vive', 'check', provider])
            assert not result.stderr
            data['core_admissions'] += 1
            result = run(name+'-declarations', [CORE/'.lake/build/bin/declarations', provider])
            assert not result.stderr
            interface = json.loads(result.stdout)
            interface_path = directory / 'interface.json'
            interface_path.write_text(result.stdout)
            data['actual_queries'] += 1
            expected = case['query_expectations']
            proc = next((p for p in interface['procedures'] if p['name'] == 'deliver'), None)
            if expected.get('exported') is False:
                assert proc is None
            for key in ('params', 'keyParams', 'orderParams'):
                if key in expected:
                    assert proc[key] == expected[key]
            record = dict(id=name, provider=provider.read_text(), source=source.read_text(), interface=interface, normal=[])
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
            for action in ('check', 'inline', 'shared'):
                program = directory / ('normal-'+action+'.vive')
                if action == 'check':
                    argv = [ROOT/'surface/vive', 'check', source, *common]
                else:
                    argv = [ROOT/'surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                            '--output', program, '--map', program.with_suffix('.map.json'), *common]
                result = run(name+'-normal-'+action, argv, code=2)
                assert not result.stdout
                reply = json.loads(result.stderr)
                assert reply['diagnostic']['code'] == case['normal_expected'] and 'Traceback' not in result.stderr
                record['normal'].append(dict(action=action, reply=reply, absent_outputs=absent(program)))
                data['normal_cli_refusals'] += 1
            program = directory / 'ordinary-inline.vive'
            probe = [sys.executable, HERE/'declaration_probe.py', source, '--provider', provider,
                     '--interface', interface_path, '--output', program, '--calls', 'inline', '--storage', 'ordinary']
            accepted = case['internal_expected'] == 'accepted'
            result = run(name+'-internal-probe', probe, code=0 if accepted else 2)
            assert not result.stderr
            reply = json.loads(result.stdout)
            assert reply['public_admission'] is False and reply['source'] == source.read_text()
            record['internal'] = reply
            if not accepted:
                assert reply['status'] == 'refused' and reply['diagnostic']['code'] == case['internal_expected']
                assert reply['diagnostic']['line'] > 0 and reply['diagnostic']['column'] > 0
                record['absent_internal_outputs'] = absent(program)
                data['internal_refusals'] += 1
            else:
                assert reply['status'] == 'internal-declaration-emission'
                data['internal_acceptances'] += 1
                for storage in ('ordinary', 'temporary', 'lazy'):
                    for calls in ('inline', 'shared'):
                        program = directory / (storage+'-'+calls+'.vive')
                        if (storage, calls) != ('ordinary', 'inline'):
                            result = run(name+'-'+storage+'-'+calls+'-emit', [sys.executable, HERE/'declaration_probe.py', source,
                                '--provider', provider, '--interface', interface_path, '--output', program,
                                '--calls', calls, '--storage', storage])
                            assert not result.stderr
                            reply = json.loads(result.stdout)
                        assert reply['status'] == 'internal-declaration-emission' and reply['public_admission'] is False
                        mappings = json.loads(program.with_suffix('.map.json').read_text())
                        assert reply['mappings'] == mappings and mappings
                        run(name+'-'+storage+'-'+calls+'-check', [CORE/'.lake/build/bin/vive', 'check', program])
                        data['emitted_admissions'] += 1
                        data['emissions'].append(dict(case=name, storage=storage, calls=calls, core=program.read_text(), reply=reply))
            data['cases'].append(record)
            save('case', name)
        assert (data['core_admissions'], data['actual_queries'], data['internal_acceptances'],
                data['internal_refusals'], data['normal_cli_refusals'], data['emitted_admissions']) == (24, 24, 3, 21, 72, 18)
        assert git('rev-parse', 'HEAD') == pin and not git('status', '--porcelain', '--', *guarded)
        data['status'] = 'passed'
        save('complete')
        print('PASS:24 Core queries;3 internal acceptances/21 refusals;72 normal refusals;18 emitted Core admissions')
    except BaseException:
        data['status'] = 'failed'
        save('failed')
        raise


if __name__ == '__main__':
    main()
