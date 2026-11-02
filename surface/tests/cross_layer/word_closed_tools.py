#!/usr/bin/env python3
"""Retain the frozen normal-tool baseline before word-call loader changes."""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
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
    corpus = json.loads((HERE / 'faults.json').read_text())
    contract = json.loads((HERE / 'tools.json').read_text())
    data = dict(status='running', route='closed-normal-word-tools-v1', source_revision=pin,
        core_tools_built_from=built, source_dirty=False, contract_freeze='bfb16fa1', corpus_freeze='3ee094f8',
        normal_admission=False, commands=[], modules=[], tool_operations=0, refusals=0,
        semantic_failure_inspections=0, core_projections=0, provider_checks=0, provider_queries=0,
        scope='Historical closed public-tool baseline only. Repairable failed inspections and checked Core declarations confer no Source or host execution authority. Candidate freshness/grant/runtime and admission remain separate.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save(stage, label=''):
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(data, indent=2) + '\n')
        temporary.replace(out / 'report.json')
        temporary = out / 'progress.tmp'
        summary = {k: v for k, v in data.items() if k not in ('commands', 'modules', 'scope')}
        summary.update(stage=stage, last_label=label, command_count=len(data['commands']))
        temporary.write_text(json.dumps(summary, indent=2) + '\n')
        temporary.replace(out / 'progress.json')

    def run(label, argv, code=0, cwd=ROOT, *, json_reply=True):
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
        assert result.returncode == code and 'Traceback' not in result.stderr, (label, result.stdout, result.stderr)
        assert not (result.stderr if code == 0 else result.stdout)
        reply = norm(result.stdout if code == 0 else result.stderr)
        return json.loads(reply) if json_reply else reply

    save('starting')
    try:
        run('python-version', [sys.executable, '--version'], json_reply=False)
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE, json_reply=False)
        for family in corpus['families']:
            name = family['id']
            directory = out / name
            directory.mkdir()
            source, provider = directory / 'source.vive', directory / 'provider.vive'
            source.write_text(family['source'])
            source.chmod(0o640)
            family = dict(family, provider=for_replay(family['provider']))
            provider.write_text(family['provider'])
            checked = run(name + '-provider-check', [CORE / '.lake/build/bin/vive', 'check', provider], json_reply=False)
            assert re.fullmatch(r'checked [1-9][0-9]* procedures\n', checked)
            data['provider_checks'] += 1
            interface = run(name + '-provider-query', [CORE / '.lake/build/bin/declarations', provider])
            data['provider_queries'] += 1
            body = '{ return deliver(mode); }' if family['inputs'] else '{ return deliver(); }'
            body_file = directory / 'body.txt'
            body_file.write_text(body)
            record = dict(family=name, source_before=source.read_text(), provider=provider.read_text(),
                source_mode_before=stat.S_IMODE(source.stat().st_mode), interface=interface, replies=[])
            data['modules'].append(record)
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
            inspected = None
            for rule in contract['routes']:
                action = rule['id']
                if action in ('check', 'api'):
                    argv = [ROOT / 'surface/vive', action, source, *(['--entry', 'run'] if action == 'api' else []), *common]
                elif action == 'context':
                    argv = [sys.executable, ROOT / 'surface/tools/context.py', source, '--entry', 'run', '--format', 'structured', *common]
                elif action in ('inline', 'shared'):
                    product = directory / (action + '.vive')
                    argv = [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                            '--output', product, '--map', product.with_suffix('.map.json'), *common]
                elif action in ('edit-inspect', 'edit-apply'):
                    argv = [ROOT / 'surface/vive', 'edit', 'inspect' if action == 'edit-inspect' else 'apply',
                            source, '--entry', 'run', *common]
                    if action == 'edit-apply':
                        argv += ['--expect', inspected['revision'], '--body-file', body_file]
                else:
                    assert action == 'core-api'
                    argv = [ROOT / 'surface/vive', 'core-api', provider, '--select', 'deliver', '--core-query', 'compiled', '--lake', lake]
                reply = run(name + '-' + action, argv, rule['exit_code'])
                data['tool_operations'] += 1
                if rule['exit_code']:
                    assert reply['status'] == rule['status'] and reply['diagnostic']['code'] == rule['diagnostic']
                    data['refusals'] += 1
                elif action == 'edit-inspect':
                    assert reply['validation'] == rule['validation'] and reply['diagnostic']['code'] == rule['diagnostic']
                    assert reply['core_admission'] == 'not-run' and reply['body'] == body
                    assert reply['revision_scope'] == 'surface-source-graph-and-core-provider-closure'
                    assert all(re.fullmatch('[0-9a-f]{40}', reply[k]) for k in ('revision', 'provider_revision'))
                    inspected = reply
                    data['semantic_failure_inspections'] += 1
                else:
                    assert action == 'core-api' and reply == interface
                    assert [p['name'] for p in reply['procedures']] == ['deliver']
                    data['core_projections'] += 1
                assert source.read_text() == family['source'] and stat.S_IMODE(source.stat().st_mode) == 0o640
                assert not list(directory.glob('.*.edit-*'))
                products = [directory / (mode + suffix) for mode in ('inline', 'shared') for suffix in ('.vive', '.map.json')]
                assert not any(p.exists() for p in products)
                record['replies'].append(dict(action=action, reply=reply, absent_products=[norm(p) for p in products],
                                             source_unchanged=True, source_mode=stat.S_IMODE(source.stat().st_mode)))
                save('route', name + '-' + action)
            record.update(source_after=source.read_text(), source_mode_after=stat.S_IMODE(source.stat().st_mode))
        for key in ('tool_operations', 'refusals', 'semantic_failure_inspections', 'core_projections', 'provider_checks', 'provider_queries'):
            assert data[key] == contract['planned'][key]
        assert len(data['commands']) == contract['planned']['commands'] == 162
        assert git('rev-parse', 'HEAD') == pin and not git('status', '--porcelain', '--', *guarded)
        data['status'] = 'passed'
        save('complete')
        print('PASS:128 closed public operations;96 refusals,16 failed inspections,16 Core projections')
    except BaseException:
        data['status'] = 'failed'
        save('failed')
        raise


if __name__ == '__main__':
    main()
