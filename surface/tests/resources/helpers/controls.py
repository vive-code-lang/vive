#!/usr/bin/env python3
"""Reject lost helper custody and detect an admitted swallowed-trap mutation."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
sys.path.insert(0, str(HERE.parent))
from exit_policy_replay import inputs, controls, PROVIDER


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generated', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    cc = shutil.which(args.cc)
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    generated = args.generated.resolve()
    text = generated.read_text()
    # Preserve the original imported modules when relocating the mutated file.
    text = re.sub(r'^import (?!storage$)(.+)$', lambda m: 'import '+os.path.relpath(
        (generated.parent/m[1]).resolve(), out), text, flags=re.M)
    procedures = re.findall(r'^proc .+?^end$', text, re.M | re.S)
    relays = [p for p in procedures if ':ExitResource' in p.splitlines()[0]
              and len(re.findall(r'^  call ', p, re.M)) == 1]
    assert len(relays) == 1, 'requires the actual generated one-call owner relay'
    relay = relays[0]
    owner = re.search(r'\b(\w+):ExitResource\b', relay)[1]
    call = re.search(r'^(  call .+ -> )(\w+) (\w+)$', relay, re.M)
    assert call and call[2] != call[3]

    def run(label, command, expected=0):
        result = subprocess.run(list(map(str, command)), cwd=CORE, text=True,
                                capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        assert result.returncode == expected, (label, result.returncode, result.stderr[-800:])
        return result

    # Dropping the owner cannot satisfy its retained error-exit contract.
    bad = out/'lost-owner.vive'
    bad.write_text(text.replace(relay, relay.replace('  return err', f'  drop {owner}\n  return err')))
    run('lost-owner', [CORE/'.lake/build/bin/vive', 'check', bad], 1)

    # Both callee exits retain custody, so swallowing the error can still admit.
    changed = relay[:call.start()] + call[1]+call[2]+' '+call[2] + relay[call.end():]
    bad = out/'swallowed-trap.vive'; bad.write_text(text.replace(relay, changed))
    run('swallowed-trap-check', [CORE/'.lake/build/bin/vive', 'check', bad])
    c = out/'swallowed-trap.c'; binary = out/'swallowed-trap'
    c.write_text(run('export', [CORE/'.lake/build/bin/nativeC', 'export', bad,
        'surface_export', 'vive_exit_policy', '--trust-foreign-module', PROVIDER]).stdout)
    run('compile', [cc, '-std=c11', '-O2', '-I', CORE/'runtime', c,
                    HERE.parent/'exit-policy-adapter.c', '-o', binary])
    cases = json.loads((HERE.parent/'exit-policy.json').read_text())['cases']
    case = next(c for c in cases if c['id'] == 'trap-after-read')
    observed = json.loads(run('observe', [binary, *inputs(case), *controls(case)]).stdout)
    assert observed != case['expected'] and observed['status'] == 'returned'
    assert observed['finalizations'] == 1 and observed['live'] == 0
    assert observed['events'] == case['expected']['events']
    report = dict(status='passed', git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),
                  compiler=run('compiler',[cc,'--version']).stdout.splitlines()[0],
                  lost_owner_rejected=True, swallowed_trap_admitted=True,
                  detected_against_case=case['id'], observed=observed,
                  limitation='Two deliberate edits to actual generated shared Core; no general native proof.')
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2)+'\n')
    print('PASS: lost owner rejected; admitted swallowed trap detected with custody still settled')


if __name__ == '__main__':
    main()
