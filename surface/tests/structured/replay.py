#!/usr/bin/env python3
"""Replay the independent structured-outcome corpus through public Core/native tools."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import oracle

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'


def observation(case):
    e = case['expected']
    return {'inputs': case['inputs'], 'ok': e['status'] == 'returned',
            'words': e.get('words', []), 'fault': None}


def caller(arity, width):
    # Interface dimensions come from the frozen independent corpus, not emitted C.
    signature = ', '.join(['uint64_t'] * arity + ['uint64_t *'] * width)
    actuals = ', '.join([f'inputs[{i}]' for i in range(arity)] + [f'&outputs[{i}]' for i in range(width)])
    return f'''#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_outcome({signature});
int main(int argc, char **argv) {{
  if (argc < 2) return 2;
  for (int a = 1; a < argc; ++a) {{
    uint64_t inputs[{max(arity,1)}] = {{0}}, outputs[{width}];
    for (int i = 0; i < {width}; ++i) outputs[i] = UINT64_C(987654321) + i;
    char *next = argv[a], *end;
    for (int i = 0; i < {arity}; ++i) {{
      inputs[i] = strtoull(next, &end, 10);
      if (end == next || (i + 1 < {arity} ? *end != ',' : *end != 0)) return 3;
      next = end + 1;
    }}
    bool ok = vive_outcome({actuals});
    if (!ok) for (int i = 0; i < {width}; ++i)
      if (outputs[i] != UINT64_C(987654321) + i) return 4;
    printf("{{\\\"inputs\\\":[");
    for (int i = 0; i < {arity}; ++i) printf("%s%" PRIu64, i ? "," : "", inputs[i]);
    printf("],\\\"ok\\\":%s,\\\"words\\\":[", ok ? "true" : "false");
    if (ok) for (int i = 0; i < {width}; ++i) printf("%s%" PRIu64, i ? "," : "", outputs[i]);
    puts("],\\\"fault\\\":null}}");
  }}
  return 0;
}}
'''


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--report', type=Path, required=True)
    p.add_argument('--cc', default='cc')
    p.add_argument('--lake', required=True)
    p.add_argument('--holdouts-only', action='store_true')
    args = p.parse_args()
    report = {'status':'running', 'passed':False, 'generated_from_surface':True,
              'oracle_freeze_commit':'a1ab7fc', 'runs':[]}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    def save():
        tmp = args.report.with_suffix('.json.tmp')
        tmp.write_text(json.dumps(report, indent=2)+'\n'); tmp.replace(args.report)
    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc, lake = shutil.which(args.cc), shutil.which(args.lake)
        if not cc or not lake: raise RuntimeError('Required compiler or pinned Lake missing')
        cc, lake = str(Path(cc).resolve()), str(Path(lake).resolve())
        env = {**os.environ, 'PATH':str(Path(lake).parent)+os.pathsep+os.environ.get('PATH','')}
        def run(label, argv):
            r = subprocess.run([str(x) for x in argv], cwd=CORE, env=env,
                               capture_output=True, text=True, timeout=180)
            (out/(label+'.stdout')).write_text(r.stdout); (out/(label+'.stderr')).write_text(r.stderr)
            if r.returncode: raise RuntimeError(f'{label}: exit {r.returncode}: {r.stderr[-2000:]}')
            return r.stdout
        def emit(label, source, entry, strategy):
            generated = out/(label+'.vive')
            run(label+'-surface', [sys.executable, ROOT/'surface/vive','emit-core-export',source,
                '--entry',entry,'--calls',strategy,'--output',generated,'--map',out/(label+'.map.json')])
            run(label+'-admission', [CORE/'.lake/build/bin/vive','check',generated])
            return generated
        def native(label, generated, arity, width, flags):
            c = out/(label+'.c'); adapter = out/(label+'-caller.c')
            c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',generated,'surface_export','vive_outcome']))
            adapter.write_text(caller(arity,width)); binary = out/label
            run(label+'-compile',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,adapter,'-o',binary])
            return binary
        report.update(git_base=run('git',['git','rev-parse','HEAD']).strip(),
                      compiler=run('compiler',[cc,'--version']).splitlines()[0],
                      lake=run('lake',[lake,'--version']).strip())
        profiles = {'O0':['-O0'], 'O2':['-O2'], 'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}
        cases, widths, source_path = oracle.corpus(), oracle.WIDTHS, HERE/'outcomes.vive'
        if args.holdouts_only:
            holdouts = json.loads((HERE/'holdouts.json').read_text())
            cases, widths, source_path = holdouts['cases'], holdouts['widths'], HERE/'holdouts.vive'
            report['oracle_freeze_commit'] = None
            report['oracle_provenance'] = holdouts['provenance']
        report['cases'] = cases; report['profiles'] = profiles
        for strategy in ('inline','shared'):
            for entry, width in widths.items():
                label = strategy+'-'+entry
                selected = [c for c in cases if c['entry']==entry]
                inputs = [','.join(map(str,c['inputs'])) or '-' for c in selected]
                wanted = [observation(c) for c in selected]
                generated = emit(label,source_path,entry,strategy)
                rows = [json.loads(s) for s in run(label+'-reference',[lake,'env','lean','--run',
                    HERE.parent/'results/Reference.lean',generated,'surface_export',*inputs]).splitlines()]
                assert rows == wanted, (label,'reference',rows,wanted)
                record = {'strategy':strategy,'entry':entry,'reference':rows,'native':{}}
                for profile, flags in profiles.items():
                    binary = native(label+'-'+profile,generated,len(selected[0]['inputs']),width,flags)
                    rows = [json.loads(s) for s in run(label+'-'+profile+'-run',[binary,*inputs]).splitlines()]
                    assert rows == wanted, (label,profile,rows,wanted)
                    record['native'][profile] = rows
                report['runs'].append(record); save()
        if args.holdouts_only:
            changed = out/'edited.vive'
            changed.write_text(source_path.read_text().replace('n + 1', 'n + 2'))
            generated = emit('edit',changed,'late_trap','inline')
            binary = native('edit',generated,1,3,['-O2'])
            actual = json.loads(run('edit-run',[binary,'0']))
            assert actual == {'inputs':[0],'ok':True,'words':[1,1,2],'fault':None}
            report['source_edit'] = {'changed_payload_detected':True,'observed':actual}
            sys.path.insert(0,str(HERE.parent))
            from integration import execute_core
            report['standalone'] = []
            bins = {name:CORE/'.lake/build/bin'/name for name in ('vive','nativeC')}
            for value in (False,True):
                directory = out/('scalar-'+str(value)); directory.mkdir()
                generated = directory/'program.vive'
                run('scalar-'+str(value),[sys.executable,ROOT/'surface/vive','emit-core',HERE/'outcomes.vive',
                    '--entry','scalar','--inputs',json.dumps([value]),'--output',generated])
                observed, _, _ = execute_core(generated,directory,cc,bins)
                expected = {'status':'ok','value':int(value)}
                assert all(v==expected for v in observed.values()), observed
                report['standalone'].append({'inputs':[value],'expected':expected,'observed':observed})
            report.update(status='passed',passed=True)
            save(); print(f'PASS: {len(cases)} late-trap/nullary/conversion holdouts x2 strategies, source edit and standalone scalar clients')
            return 0
        report['mutations'] = []
        for label, replacement in [('swapped-errors','Both(last,error)'), ('lost-cleanup','Read(error)')]:
            changed = out/(label+'-source.vive')
            changed.write_text((HERE/'outcomes.vive').read_text().replace('Both(error,last)', replacement))
            generated = emit(label,changed,'combine','inline')
            binary = native(label,generated,3,3,['-O2'])
            actual = json.loads(run(label+'-run',[binary,'3,41,53']))
            assert actual['ok'] and actual != observation({'inputs':[3,41,53], 'expected':oracle.expected('combine',[3,41,53])})
            report['mutations'].append({'name':label,'admitted':True,'detected':True,'observed':actual})
        stale = out/'stale-padding.vive'
        stale.write_text(re.sub(r'\bset v2 \S+', 'set v2 1', (out/'inline-cleared.vive').read_text()))
        run('stale-admission',[CORE/'.lake/build/bin/vive','check',stale])
        binary = native('stale-padding',stale,1,3,['-O2'])
        actual = json.loads(run('stale-padding-run',[binary,'63']))
        assert actual['ok'] and actual['words'] == [0,0,1]
        report['mutations'].append({'name':'stale-inactive-payload','admitted':True,'detected':True,'observed':actual})
        report.update(status='passed',passed=True,limitations=[
            'Only flat scalar-payload outcomes; no records, nested outcomes, resource payloads or generated cleanup.',
            'Native compiler/renderer remain trusted; no formal Surface refinement or application parity claim.',
            'Caller supplies distinct aligned writable outputs; traps leave every output untouched.'])
        save(); print(f'PASS: {len(cases)} cases x2 strategies, reference/O0/O2/sanitized and three mutations')
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error)); save()
        print('FAIL:',error,file=sys.stderr); return 1
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
