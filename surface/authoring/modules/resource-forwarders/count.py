#!/usr/bin/env python3
"""Count qualified complete resource-forwarding sources, including shared setup."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.resource_forwarding_evidence import validate


def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    assert tiktoken.__version__=='0.12.0'
    report_path=ROOT/'docs/spec/results/surface-resource-forwarding.json'
    evidence=json.loads(report_path.read_text());validate(evidence)
    fixtures=ROOT/'surface/tests/modules/resource-forwarders'
    shared=[ROOT/'surface/tests/modules/resources'/name for name in ('worker.vive','mirror.vive')]
    provider=ROOT/'surface/tests/resources/nested/library.vive'
    arms={variant:[fixtures/(variant+'.vive'),fixtures/('bridge-'+variant+'.vive')]
          for variant in ('alias','explicit')}
    inputs={Path(__file__),report_path,provider,*shared,*arms['alias'],*arms['explicit']}
    assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0
    subprocess.check_output(['git','ls-files','--error-unmatch','--',
        *(p.relative_to(ROOT).as_posix() for p in sorted(inputs))],cwd=ROOT)
    for path in {provider,*shared,*arms['alias'],*arms['explicit']}:
        assert path.read_bytes()==subprocess.check_output(['git','show',
            evidence['execution_source']+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT)
    source=git('rev-parse','HEAD');counts={}
    for name in ('cl100k_base','o200k_base'):
        encoding=tiktoken.get_encoding(name)
        def count(path):return len(encoding.encode(path.read_text(),disallowed_special=()))
        common=sum(count(path) for path in shared)
        setup=count(provider)
        rows={variant:dict(client_and_bridge=sum(count(path) for path in paths),
                          per_file={p.relative_to(ROOT).as_posix():count(p) for p in paths})
              for variant,paths in arms.items()}
        for row in rows.values():
            row['complete_surface']=row['client_and_bridge']+common
            row['including_provider']=row['complete_surface']+setup
        counts[name]=dict(arms=rows,shared_surface=common,provider=setup,
            ratios={field:rows['alias'][field]/rows['explicit'][field]
                    for field in ('client_and_bridge','complete_surface','including_provider')})
    result=dict(status='counted-after-finite-behavior-checks',source=source,
        execution_source=evidence['execution_source'],core_tools_built_from=evidence['core_tools_built_from'],
        tokenizer='tiktoken '+tiktoken.__version__,inputs=sorted(p.relative_to(ROOT).as_posix() for p in inputs),
        counts=counts,limits=['Surface alias versus explicit Surface wrappers; no new Core authoring denominator.',
            'Sum of complete per-file tokens, including private shadow controls and both nominal modules; no minification.',
            'Provider included once in complete setup; native observer and runtime implementation excluded equally.',
            'This is a visible development fixture, not an application distribution or whole-agent study.',
            'No binary-size or runtime performance claim.'])
    assert source==git('rev-parse','HEAD')
    assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(counts,indent=2))


if __name__=='__main__':main()
