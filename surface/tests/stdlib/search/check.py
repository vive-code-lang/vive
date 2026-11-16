"""Ordinary std.search reuse and eight independently frozen word-window histories."""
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
    packet = json.loads((HERE/'CASES.json').read_text())
    pin = packet['reused_packet']
    raw = subprocess.check_output(['git', 'show', pin['revision']+':'+pin['path']], cwd=ROOT)
    blob = subprocess.check_output(['git', 'hash-object', '--stdin'], cwd=ROOT, input=raw).decode().strip()
    if blob != pin['blob']:
        raise ValueError('pinned original literal identity')
    rows = json.loads(raw)['normal']
    if len(rows) != 16:
        raise ValueError('original sixteen literal histories')
    result = []
    for name, index in [('bounds', None), ('lower', 1), ('upper', 2)]:
        cases = [dict(id=row['id'], backing=row['backing'], begin=row['begin'], end=row['end'],
            inputs=row['inputs'], words=row['expected']['words'] if index is None else [row['expected']['words'][index]])
            for row in rows]
        result.append(word_tape.Entry(name, 3 if index is None else 1, cases))
    result.append(word_tape.Entry('window', 3, packet['windows']))
    return result, raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='gcc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    files = [ROOT/'surface/std/search.vive', HERE/'CASES.json', HERE/'CONTRACT.md', HERE/'client.vive',
             HERE/'policy.vive', Path(__file__), ROOT/'surface/tests/cross_layer/word_tape.py',
             word_tape.REFERENCE, *compiler_paths(ROOT)]
    identities = {str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest() for path in files}
    report = dict(status='running', revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        inputs=identities, commands=[], reference=[], native=[],
        tools={name:hashlib.sha256((word_tape.TOOLS/name).read_bytes()).hexdigest() for name in ['surfaceCompiler', 'vive','nativeC']},
        limits='Sixteen reused sorted-search literals with two scalar projections, eight new manual window histories. Preconditions apply only to selected spans; no sortedness proof, fresh Core, native theorem, performance or whole-agent gate.')
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    for path in files:
        target=out/'captured'/path.relative_to(ROOT)
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(path,target)
    project=out/'project'
    (project/'std').mkdir(parents=True)
    shutil.copy2(ROOT/'surface/std/search.vive', project/'std/search.vive')
    for name in ['client','policy']:shutil.copy2(HERE/(name+'.vive'),project/(name+'.vive'))
    def run(argv,cwd=ROOT):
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
        selected, original = entries()
        (out/'original-search-literals.json').write_bytes(original)
        word_tape.check(project/'client.vive',selected,out/'products',lake=args.lake,cc=args.cc,report=report,save=save)
        if len(report['reference'])!=112 or len(report['native'])!=224:
            raise ValueError('complete original/projection/window comparisons')
        report['status']='passed';save()
    except Exception as error:
        report.update(status='failed',error=str(error));save();raise


if __name__ == '__main__':
    main()
