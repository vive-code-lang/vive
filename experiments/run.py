#!/usr/bin/env python3
import asyncio
from datetime import datetime, timezone
import json
import sys
from pathlib import Path
import parallel
import resources
import ssh_faults
import size
import size_optimization
import sharing
import defra_counter

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'docs/vive/results'


def resource_run():
    results = []
    for name, program, expected in resources.fixtures():
        result = resources.check(program)
        codes = [d['code'] for d in result['diagnostics']]
        assert (not codes if expected is None else expected in codes), (name, expected, result)
        results.append(dict(name=name, expected_code=expected, passed=True, program=program, result=result))
    return dict(scope='acyclic resource-IR checker plus controlled fake SSH faults', fixtures=results,
                runtime_faults=asyncio.run(ssh_faults.run()),
                unrun=['Full source resource/type checking', 'Real SSH authentication, network partition and remote close',
                       'Repeated cancellation during cleanup', 'Compiler async lowering', 'Loop fixed points and full borrow analysis'])


def main():
    requested = sys.argv[1] if len(sys.argv) > 1 else 'all'
    DEST.mkdir(parents=True, exist_ok=True)
    if requested=='defra-counter':
        result=defra_counter.run()
        (DEST/'defra-counter.json').write_text(json.dumps(result,indent=2)+'\n')
        print('defra-counter: results written to docs/vive/results/defra-counter.json',flush=True)
        return
    for name, function in [('resources', resource_run), ('size', size.run), ('parallel', parallel.run),
                           ('size-optimization',size_optimization.run),('generic-sharing',sharing.run)]:
        advanced=name in ('size-optimization','generic-sharing')
        if not (requested==name or requested=='all-research' or (requested=='all' and not advanced)): continue
        result = function(); result['recorded_at'] = datetime.now(timezone.utc).isoformat()
        (DEST / (name + '.json')).write_text(json.dumps(result, indent=2) + '\n')
        print(f'{name}: results written to docs/vive/results/{name}.json', flush=True)


if __name__ == '__main__':
    main()
