#!/usr/bin/env python3
"""Exercise real checked edits through Surface, Core reference and native output."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCE = '''module edits;
domain Tiny = 0..10;
inc(n) -> Tiny { return n + 1; }
pub twice(n: Tiny) -> Tiny { return inc(inc(n)); }
'''
DRIVER = r'''#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
extern bool vive_edited(uint64_t, uint64_t *);
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  uint64_t out = UINT64_C(123456789);
  bool ok = vive_edited(strtoull(argv[1], NULL, 10), &out);
  if (!ok && out != UINT64_C(123456789)) return 3;
  if (ok) printf("{\"status\":\"ok\",\"value\":%" PRIu64 "}\n", out);
  else puts("{\"status\":\"trap\"}");
  return 0;
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    args = parser.parse_args()
    report = {'status':'running', 'passed':False, 'cases':[]}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2)+'\n'); temp.replace(args.report)
    def run(label, argv, expected_exit=0):
        result = subprocess.run([str(x) for x in argv], cwd=ROOT, capture_output=True, text=True, timeout=120)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        if result.returncode != expected_exit:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-2000:]}')
        return result
    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc = shutil.which(args.cc) if args.cc else None
        if not cc:
            raise RuntimeError('C compiler required; no skipped stage may pass')
        report.update(git_base=run('git', ['git','rev-parse','HEAD']).stdout.strip(),
            compiler=run('compiler', [cc,'--version']).stdout.splitlines()[0],
            source_paths=['surface/tools/edit.py','surface/tests/edit_integration.py','surface/compiler/'])
        source = out/'source.vive'; source.write_text(SOURCE)
        body = out/'body.txt'; body.write_text('{ return n + 2; }')
        driver = out/'driver.c'; driver.write_text(DRIVER)
        editor = [sys.executable, ROOT/'surface/tools/edit.py']
        context = json.loads(run('inspect', [*editor,'inspect',source,'--entry','inc']).stdout)
        assert context['body'] == '{ return n + 1; }' and context['validation']=='surface-check-passed'
        native = ROOT/'core/.lake/build/bin/nativeC'
        for stage, added in (('before',2),('after',4)):
            if stage == 'after':
                reply = json.loads(run('apply', [*editor,'apply',source,'--entry','inc','--expect',context['revision'],
                                                '--body-file',body]).stdout)
                assert reply['status']=='applied' and reply['validation']=='surface-check-passed'
                assert source.read_text()==SOURCE.replace('n + 1','n + 2')
                stale = run('stale', [*editor,'apply',source,'--entry','inc','--expect',context['revision'],
                                     '--body-file',body], 2)
                assert json.loads(stale.stderr)['code']=='E_STALE'
                assert source.read_text()==SOURCE.replace('n + 1','n + 2')
                report['edit']={'applied':True,'stale_retry':'rejected-unchanged','validation':'surface-check-passed'}
            for strategy in ('inline','shared'):
                prefix = stage+'-'+strategy
                core, c = out/(prefix+'.vive'), out/(prefix+'.c')
                run(prefix+'-emit', [sys.executable,ROOT/'surface/vive','emit-core-export',source,
                    '--entry','twice','--calls',strategy,'--output',core])
                c.write_text(run(prefix+'-c', [native,'export',core,'surface_export','vive_edited']).stdout)
                binaries = {}
                for opt in ('0','2'):
                    binary = out/(prefix+'-O'+opt)
                    run(prefix+'-build-'+opt, [cc,'-std=c11','-O'+opt,'-I',ROOT/'core/runtime',c,driver,'-o',binary])
                    binaries[opt] = binary
                for n in (*range(13),65535,2**32,2**64-1):
                    # Literal domain and exact arithmetic; no parser/compiler oracle.
                    wanted = {'status':'ok','value':n+added} if 0<=n<=10-added else {'status':'trap'}
                    raw = json.loads(run(prefix+'-reference-'+str(n), [native,'reference',core,'surface_export',n]).stdout)
                    assert raw == ({'status':'ok','result':n+added} if wanted['status']=='ok' else {'status':'err','result':None})
                    outcomes = {'reference':raw}
                    for opt, binary in binaries.items():
                        observed = json.loads(run(prefix+'-run-'+opt+'-'+str(n), [binary,n]).stdout)
                        assert observed==wanted, (stage,strategy,opt,n,observed,wanted)
                        outcomes['native-O'+opt]=observed
                    report['cases'].append({'stage':stage,'strategy':strategy,'input':n,'expected':wanted,'outcomes':outcomes})
                save()
        report.update(status='passed',passed=True,limitations=[
            'Finite scalar edit fixture, not a correspondence theorem or resource contract.',
            'Editor validates Surface only; this runner separately exercises actual Core and native paths.',
            'Source revision does not bind compiler/dependency identity; edits use the current checker.',
            'Cooperating editor processes serialize; unrelated writers do not obey the advisory lock.',
            'Git base alone does not attest uncommitted source; publish with the implementation checkpoint.'])
        save(); print(f'PASS: {len(report["cases"])} before/after strategy cases through reference and native O0/O2'); return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error)); save()
        print(f'FAIL: {error}',file=sys.stderr); return 1


if __name__=='__main__':
    raise SystemExit(main())
