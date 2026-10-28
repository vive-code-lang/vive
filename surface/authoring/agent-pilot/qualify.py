"""Qualify the pilot grader before any model generation; preserve wrong controls."""
import argparse
import json
from pathlib import Path
import subprocess

from grader import HERE, ROOT, grade, shape, source_text


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', source=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        core_tools_built_from=args.core_tools_built_from, controls={}, mutations={})
    try:
        tasks = json.loads((HERE.parent/'tasks.json').read_text())['tasks']
        for task in tasks:
            for language in ('surface', 'core'):
                key = task['id']+'-'+language
                result = grade(task, language, (HERE.parent/language/(task['id']+'.vive')).read_text(),
                               out/key, args.lake)
                report['controls'][key] = result
                assert result['accepted'], (key, result['feedback'])
                print(key+': accepted', flush=True)
            modern = grade(task, 'core', (HERE/'controls'/(task['id']+'.vive')).read_text(),
                           out/(task['id']+'-compact-core'), args.lake)
            report['controls'][task['id']+'-compact-core'] = modern
            assert modern['accepted'], modern['feedback']
        task = next(t for t in tasks if t['id']=='implication')
        core = (HERE.parent/'core/implication.vive').read_text()
        for name, source in [('missing-bound', core.replace('  le a 1 else failed\n', '')),
                             ('wrong-result', core.replace('select.eq out a 0 1 b', 'set out 0'))]:
            result = grade(task, 'core', source, out/name, args.lake)
            assert result['stage'] == 'reference' and not result['accepted'], result
            assert any(c['label']=='core-export' and c['exit_code']==0 for c in result['commands'])
            report['mutations'][name] = result
        assert source_text('```vive\nx\n```') == ('x\n', 'enclosing-fence-removed')
        assert not shape('triangle','surface','// while i < n { i = i + 1; }\npub solve(n: Count) -> Total { return 0; }')
        assert not shape('compose','core','proc solve in n:word out?:word ok = out err =\nset out n\nreturn ok\nend')
        report['status'] = 'passed'
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        (out/'qualification.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
