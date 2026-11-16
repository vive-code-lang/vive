#!/usr/bin/env python3
"""Compare actual public Core queries with the independently reviewed exit table."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.native import Provider
from surface.tests.fixtures.operations import Unit
from surface.tools.core_declarations import select_operations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--core-tools-built-from')
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    tools = None
    if args.core_tools_built_from:
        tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
        subprocess.run(['git', 'diff', '--exit-code', tools, '--', 'core'], cwd=ROOT,
                       check=True, capture_output=True, text=True)
    provider = ROOT/'core/bench/resource/owned-read/protocol.vive'
    argv = [str(ROOT/'surface/vive'), 'core-api', str(provider), '--core-query', 'compiled',
            '--lake', str(args.lake.resolve())]
    query = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=180)
    (out/'query.stdout').write_text(query.stdout)
    (out/'query.stderr').write_text(query.stderr)
    assert query.returncode == 0, query.stderr
    interface = json.loads(query.stdout)
    expected = json.loads((HERE/'roles.json').read_text())['procedures']
    assert {p['name'] for p in interface['procedures']} == set(expected)
    selected = select_operations(interface, expected)
    provider = Provider(provider, interface, out)
    contracts = {}
    constants = {'submit': {'allow': 1}, 'target_first': {'value': 0},
                 'target_alone': {'value': 0}, 'target_after_ack': {'value': 0}}
    for proc in selected['procedures']:
        name = proc['name']
        assert {edge:[f['name'] for f in proc['formals'] if f[edge]]
                for edge in expected[name]} == expected[name], name
        bindings = constants.get(name,{})
        arguments = ','.join(f'{key}:{value}' for key,value in bindings.items())
        unit = Unit(f'module fixture; finish=core.{name}({arguments});',provider)
        contract = unit.contract()
        for edge,wanted in expected[name].items():
            assert list(unit.roles(edge)) == [n for n in wanted if n not in bindings], (name,edge)
        assert contract['bound_literals'] == bindings
        core,mappings = unit.emit()
        assert f'  call {name} ' in core and mappings
        contracts[name] = contract
    report = dict(status='passed', source_revision=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        working_changes=subprocess.check_output(['git', 'status', '--porcelain', '--',
            'core/Vive/Surface/Operations', 'surface/tests/fixtures/operations.py',
            'surface/tests/operations/source', 'core'], cwd=ROOT, text=True).splitlines(),
        query=dict(argv=[s.replace(str(args.lake.resolve()), '$LAKE').replace(str(ROOT), '$VIVE_ROOT') for s in argv],
            exit_code=query.returncode, stderr=query.stderr, interface=interface), contracts=contracts, core_tools_built_from=tools,
        source_admission=True, surface_lowering=True, native_execution=False,
        limits='Native Surface checking and private unit emission from fresh Core declarations. No client execution.')
    (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(f'PASS: {len(contracts)} actual public declarations, {len(constants)} literal specializations and both complete exits')


if __name__ == '__main__':
    main()
