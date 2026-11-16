"""Replay frozen little-endian bytes through ordinary Source, Core and native C."""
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
from surface.tests.cross_layer import byte_tape


def entries():
    data = json.loads((HERE / 'CASES.json').read_text())
    groups = {name: byte_tape.Entry(name, 'write' in name, 2, [])
              for name in ['read', 'write', 'window_read', 'window_write', 'read_be']}
    for row in data['fields']:
        wire = bytes.fromhex(row['wire'])
        width, value = len(wire), int(row['value_hex'], 16)
        source = wire + b'\xb5\x80'
        target = b'\xc7' * width + b'\xdc\x05'
        groups['read'].cases.extend([
            byte_tape.Case(row['id'], source, (width,), (0, value), source),
            byte_tape.Case(row['id']+'-short', wire[:-1], (width,), (1, 0), wire[:-1])])
        groups['write'].cases.extend([
            byte_tape.Case(row['id'], target, (width, value), (0, width), wire+target[width:]),
            byte_tape.Case(row['id']+'-short', target[:width-1], (width, value), (1, 0), target[:width-1])])
    for row in data['bounds']:
        groups[row['entry']].cases.append(byte_tape.Case(row['id'], bytes.fromhex(row['data']),
            tuple(row['inputs']), None if row['words'] is None else tuple(row['words']), bytes.fromhex(row['final'])))
    if sum(len(entry.cases) for entry in groups.values()) != 55:
        raise ValueError('frozen 55-history inventory')
    return list(groups.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='gcc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    capture = [ROOT/'surface/std/le.vive', ROOT/'surface/std/be.vive', HERE/'client.vive',
               HERE/'CASES.json', HERE/'CONTRACT.md', Path(__file__),
               ROOT/'surface/tests/cross_layer/byte_tape.py', byte_tape.REFERENCE,
               *compiler_paths(ROOT)]
    report = dict(status='running', revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        inputs={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest() for path in capture},
        commands=[], histories=55, Reference=0, native=0,
        tools={name:hashlib.sha256((byte_tape.TOOLS/name).read_bytes()).hexdigest() for name in ['surfaceCompiler', 'vive','nativeC']},
        limits='Finite literal byte histories using unchanged public byte-tape observer and prebuilt Core tools; no fresh Core/native theorem, performance, Rust-host or whole-agent cost claim.')
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    for path in capture:
        target=out/'captured'/path.relative_to(ROOT)
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(path,target)
    project = out/'project'
    (project/'std').mkdir(parents=True)
    for name in ['le','be']:shutil.copy2(ROOT/'surface/std'/(name+'.vive'),project/'std'/(name+'.vive'))
    shutil.copy2(HERE/'client.vive',project/'client.vive')
    def run(argv,cwd=ROOT):
        result=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180)
        report['commands'].append(dict(argv=list(map(str,argv)),cwd=str(cwd),returncode=result.returncode,
            stdout=result.stdout,stderr=result.stderr));save()
        if result.returncode:raise ValueError(result.stderr[-3000:])
        return result.stdout
    byte_tape.run=run
    try:
        save()
        byte_tape.check(project/'client.vive',entries(),out/'products',lake=args.lake,cc=args.cc)
        if any(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest for name,digest in report['inputs'].items()):
            raise ValueError('captured input changed')
        report.update(status='passed',Reference=110,native=220)
        save()
    except Exception as error:
        report.update(status='failed',error=str(error));save();raise


if __name__ == '__main__':
    main()
