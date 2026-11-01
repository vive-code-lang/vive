#!/usr/bin/env python3
"""Retain the actual closed byte-tool baseline without granting byte admission."""
import argparse
import json
from pathlib import Path
import re
import stat
import subprocess
import sys

ROOT = Path(subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True).strip())
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--contract-freeze', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    corpus = json.loads(args.corpus.read_text())
    lake, out = args.lake.absolute(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    provider = ROOT / corpus['library']
    core = ROOT / 'core/.lake/build/bin'
    guarded = ['core', 'surface/compiler', 'surface/tools', 'surface/tests/cross_layer',
               str(args.corpus.resolve().relative_to(ROOT)), corpus['library']]

    def git(*options):
        return subprocess.check_output(['git', *options], cwd=ROOT, text=True).strip()

    def dirty():
        return git('status', '--porcelain', '--', *guarded)

    pin, built = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    assert not dirty() and not git('diff', built, pin, '--', 'core')
    freeze = git('rev-parse', args.contract_freeze)
    frozen = subprocess.check_output(['git', 'show', freeze + ':' + str(args.corpus.resolve().relative_to(ROOT))], cwd=ROOT)
    assert frozen == args.corpus.read_bytes(), 'contract differs from its reviewed freeze'
    data = dict(status='running', route='closed-normal-byte-tools-v1', source_revision=pin,
                core_tools_built_from=built, contract_freeze=freeze, source_dirty=False, normal_byte_admission=False,
                runtime_execution='not-run', provider=provider.read_text(), commands=[], cases=[],
                tool_operations=0, refusals=0, repair_inspections=0, checked_queries=0)

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out / 'report.tmp'
        path.write_text(json.dumps(data, indent=2) + '\n')
        path.replace(out / 'report.json')

    def run(label, argv, code=0, cwd=ROOT):
        result = run_process(argv, cwd=cwd, timeout=90)
        data['commands'].append(dict(label=label, argv=[norm(a) for a in argv], cwd=norm(cwd),
                                    exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == code and not (result.stderr if code == 0 else result.stdout), (label,result.stdout,result.stderr)
        assert 'Traceback' not in result.stderr
        return json.loads(result.stdout if code == 0 else result.stderr)

    save()
    try:
        # Versions/checker use plain text; command receipts still preserve them.
        for label, argv, cwd in [('python-version', [sys.executable, '--version'], ROOT),
                                  ('lean-version', [lake, 'env', 'lean', '--version'], ROOT / 'core'),
                                  ('provider-check', [core / 'vive', 'check', provider], ROOT)]:
            result = run_process(argv, cwd=cwd, timeout=90)
            data['commands'].append(dict(label=label, argv=[norm(a) for a in argv], cwd=norm(cwd),
                exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
            save()
            assert result.returncode == 0 and not result.stderr
            if label == 'provider-check':assert re.fullmatch(r'checked [1-9][0-9]* typed procedures\n', result.stdout)
        interface = run('provider-query', [core / 'declarations', provider])
        selected, = [p for p in interface['procedures'] if p['name'] == 'av1_sized_obu_header']
        for key, expected in corpus['query_contract'].items():
            assert selected[key] == expected, key
        data['interface'] = interface
        for form, text in corpus['sources'].items():
            directory = out / form
            directory.mkdir()
            source, body = directory / 'source.vive', directory / 'body.txt'
            source.write_text(text)
            source.chmod(0o640)
            body.write_text('{ return Err; }')
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
            inspection = None
            for rule in corpus['routes']:
                action = rule['id']
                product, mapping = directory / (action + '.vive'), directory / (action + '.map.json')
                if action == 'context':
                    argv = [sys.executable, ROOT / 'surface/tools/context.py', source, '--entry', 'run', '--format', 'structured', *common]
                elif action in ('inline', 'shared'):
                    argv = [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                            '--output', product, '--map', mapping, *common]
                elif action in ('inspect', 'apply'):
                    argv = [ROOT / 'surface/vive', 'edit', action, source, '--entry', 'run', *common]
                    if action == 'apply':
                        argv += ['--expect', inspection['revision'] if inspection and 'revision' in inspection else '0' * 40,
                                 '--body-file', body]
                elif action == 'core-api':
                    argv = [ROOT / 'surface/vive', 'core-api', provider, '--select', selected['name'], '--core-query', 'compiled', '--lake', lake]
                else:
                    argv = [ROOT / 'surface/vive', action, source, *(['--entry', 'run'] if action == 'api' else []), *common]
                code = rule['closed_exit'] if form == 'root' else rule['window_exit']
                reply = run(form + '-' + action, argv, code)
                data['tool_operations'] += 1
                if action == 'core-api':
                    assert reply['procedures'] == [selected]
                    data['checked_queries'] += 1
                elif code == 0:
                    assert form == 'root' and action == 'inspect'
                    assert reply['validation'] == 'surface-check-failed' and reply['core_admission'] == 'not-run'
                    assert reply['diagnostic']['code'] == 'S_RESOURCE' and re.fullmatch('[0-9a-f]{40}', reply['revision'])
                    data['repair_inspections'] += 1
                else:
                    assert reply['status'] == 'rejected'
                    assert reply['diagnostic']['code'] == ('S_RESOURCE' if form == 'root' else 'S_SYNTAX')
                    data['refusals'] += 1
                if action == 'inspect':inspection = reply
                assert source.read_text() == text and stat.S_IMODE(source.stat().st_mode) == 0o640
                assert not product.exists() and not mapping.exists() and not list(directory.glob('.*.edit-*'))
                data['cases'].append(dict(form=form, action=action, reply=reply, source_before=text, source_after=source.read_text(),
                    source_mode=0o640, absent_products=[norm(product), norm(mapping)], edit_temporaries=0))
                save()
        assert len(data['commands']) == 20 and data['tool_operations'] == 16
        assert (data['refusals'], data['repair_inspections'], data['checked_queries']) == (13,1,2)
        assert git('rev-parse', 'HEAD') == pin and not dirty() and provider.read_text() == data['provider']
        data['status'] = 'passed'
        save()
    except BaseException:
        data['status'] = 'failed'
        save()
        raise
    print('PASS:20commands/16closed byte operations,13refusals,1repair inspection,2Core queries;no runtime')


if __name__ == '__main__':
    main()
