#!/usr/bin/env python3
"""Check the frozen operation source neighbors with the actual Core executable."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--corpus', type=Path, default=HERE/'rejections.json')
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    corpus_path = args.corpus.resolve()
    corpus = json.loads(corpus_path.read_text())
    fixtures = corpus_path.parent
    provider = ROOT/corpus['provider']
    shutil.copy2(provider, out/'protocol.vive')
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools_revision = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    subprocess.run(['git', 'diff', '--exit-code', tools_revision, '--', 'core'],
                   cwd=ROOT, check=True, capture_output=True, text=True)
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools_revision,
        provider=corpus['provider'], checks=[], source_only=True,
        surface_lowering=False, reference_execution=False, native_execution=False)
    report['working_changes'] = subprocess.check_output(
        ['git', 'status', '--porcelain', '--', str(HERE.relative_to(ROOT)),
         str(fixtures.relative_to(ROOT)), corpus['provider']],
        cwd=ROOT, text=True).splitlines()
    def save():
        temp = out/'report.tmp'
        temp.write_text(json.dumps(report, indent=2)+'\n')
        os.replace(temp, out/'report.json')
    save()
    try:
        for case in corpus['cases']:
            source = (fixtures/case['control']).read_text()
            if case.get('issuer_fixture'):
                source = provider.read_text()+'\n'+source
            altered = source
            for edit in case['edits']:
                assert altered.count(edit['old']) == 1, (case['id'], edit['old'])
                altered = altered.replace(edit['old'], edit['new'], 1)
            row = dict(id=case['id'], control=case['control'])
            report['checks'].append(row)
            for mode, text in (('positive', source), ('negative', altered)):
                path = out/(case['id']+'-'+mode+'.vive')
                path.write_text(text)
                argv = [ROOT/'core/.lake/build/bin/vive', 'check', path]
                proc = subprocess.run(argv,
                    cwd=ROOT/'core', capture_output=True, text=True, timeout=60)
                normalize = lambda s: s.replace(str(out), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
                row[mode] = dict(exit_code=proc.returncode,
                    argv=[normalize(str(arg)) for arg in argv],
                    stdout=normalize(proc.stdout), stderr=normalize(proc.stderr))
                save()
                expected = 0 if mode == 'positive' else 1
                assert proc.returncode == expected, (case['id'], mode, proc.stderr)
                if mode == 'negative':
                    assert case['diagnostic'] and case['diagnostic'] in proc.stderr, (case['id'], proc.stderr)
                    lines = text.splitlines()
                    assert lines.count(case['at']) == 1, case['id']
                    assert f':{lines.index(case["at"])+1}:' in proc.stderr, (case['id'], proc.stderr)
        report['status'] = 'passed'
        save()
        print(f"PASS: {len(report['checks'])} positive/misuse pairs; source admission only")
    except Exception as error:
        report.update(status='failed', error=repr(error))
        save()
        raise


if __name__ == '__main__':
    main()
