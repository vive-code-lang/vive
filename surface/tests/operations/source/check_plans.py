#!/usr/bin/env python3
"""Compare actual public Core queries with the independently reviewed exit table."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT/'surface'))
from compiler.core_calls import CoreLibrary
from compiler.operation_calls import Slot, project


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    provider = ROOT/'core/bench/resource/owned-read/protocol.vive'
    argv = [str(ROOT/'surface/vive'), 'core-api', str(provider), '--core-query', 'compiled',
            '--lake', str(args.lake.resolve())]
    query = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=180)
    (out/'query.stdout').write_text(query.stdout)
    (out/'query.stderr').write_text(query.stderr)
    assert query.returncode == 0, query.stderr
    interface = json.loads(query.stdout)
    library = CoreLibrary(provider, interface)
    expected = json.loads((HERE/'roles.json').read_text())['procedures']
    assert library.names == set(expected), 'public operation set changed'
    plans = []
    for name, exits in expected.items():
        plan = project(library, name)
        assert {edge: list(plan.roles(edge)) for edge in exits} == exits, name
        root = Slot('root', 'slice<word>')
        actuals = {f.name: root if f.name == plan.root else Slot(
            f.name, f.core_type, root if f.anchor else None) for f in plan.formals}
        live = frozenset(actuals[role] for role in exits['entry'])
        bound = plan.bind(actuals)
        for edge in ('ok', 'err'):
            assert bound.advance(live, edge) == frozenset(actuals[role] for role in exits[edge]), (name, edge)
        plans.append(asdict(plan))
    report = dict(status='passed', source_revision=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        working_changes=subprocess.check_output(['git', 'status', '--porcelain', '--',
            'surface/compiler/operation_calls.py', 'surface/tests/operations/source', 'core'], cwd=ROOT, text=True).splitlines(),
        query=dict(argv=[s.replace(str(args.lake.resolve()), '$LAKE').replace(str(ROOT), '$VIVE_ROOT') for s in argv],
            exit_code=query.returncode, stderr=query.stderr, interface=interface), plans=plans,
        source_admission=False, surface_lowering=False, native_execution=False,
        limits='Query refresh and internal role projection only. No runtime, event-authority, disposal or fault certificate.')
    (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(f'PASS: {len(plans)} actual public declarations and both complete exit projections')


if __name__ == '__main__':
    main()
