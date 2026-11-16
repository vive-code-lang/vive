"""Ordinary std.words traversal and 24 independently frozen literal histories."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths
from surface.tests.cross_layer import word_tape


def entries():
    rows = json.loads((HERE/'CASES.json').read_text())['cases']
    if len(rows) != 24:
        raise ValueError('24 frozen independent literal histories')
    return [word_tape.Entry(name, 2 if name.endswith('find') else 1,
            [row for row in rows if row['entry'] == name])
            for name in dict.fromkeys(row['entry'] for row in rows)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='gcc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    files = [ROOT/'surface/std/words.vive', HERE/'CASES.json', HERE/'CONTRACT.md', HERE/'client.vive',
             HERE/'policy.vive', Path(__file__), ROOT/'surface/tests/cross_layer/word_tape.py',
             word_tape.REFERENCE, *compiler_paths(ROOT)]
    identities = {str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest() for path in files}
    report = dict(status='running', revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        inputs=identities, commands=[], reference=[], native=[],
        tools={name:hashlib.sha256((word_tape.TOOLS/name).read_bytes()).hexdigest() for name in ['surfaceCompiler', 'vive','nativeC']},
        limits='24 independent literal readonly traversal histories. Checked total overflow, successful missing outcome and selected windows remain distinct; captured working sources/prebuilt Core tools, not fresh Core, native theorem, performance or whole-agent gate.')
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    for path in files:
        target=out/'captured'/path.relative_to(ROOT)
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(path,target)
    project=out/'project'
    (project/'std').mkdir(parents=True)
    shutil.copy2(ROOT/'surface/std/words.vive', project/'std/words.vive')
    for name in ['client','policy']:shutil.copy2(HERE/(name+'.vive'),project/(name+'.vive'))
    def run(argv,cwd=ROOT):
        if subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()!=report['revision']:
            raise ValueError('HEAD changed during qualification')
        if any(hashlib.sha256((word_tape.TOOLS/name).read_bytes()).hexdigest()!=digest for name,digest in report['tools'].items()):
            raise ValueError('Core tools changed')
        if any(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest for name,digest in identities.items()):
            raise ValueError('input changed')
        result=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180)
        report['commands'].append(dict(argv=list(map(str,argv)),cwd=str(cwd),returncode=result.returncode,
            stdout=result.stdout,stderr=result.stderr));save()
        if result.returncode:raise ValueError(result.stderr[-3000:])
        return result.stdout
    word_tape.run=run
    try:
        save()
        selected = entries()
        word_tape.check(project/'client.vive',selected,out/'products',lake=args.lake,cc=args.cc,report=report,save=save)
        if len(report['reference'])!=48 or len(report['native'])!=96:
            raise ValueError('complete literal/window comparisons')
        report['status']='passed';save()
    except Exception as error:
        report.update(status='failed',error=str(error));save();raise


if __name__ == '__main__':
    main()
