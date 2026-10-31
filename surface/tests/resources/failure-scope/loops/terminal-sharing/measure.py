#!/usr/bin/env python3
"""Compare fresh explicit/original/shared native artifacts after runtime gates."""
import argparse
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
evidence=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts-root',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args();root=args.artifacts_root.resolve();target=args.report.resolve()
    assert not target.exists();target.parent.mkdir(parents=True,exist_ok=True)
    names=['explicit','original','original-narrow','original-shadow','original-nested',
        'shared','malformed','wrong-break','shared-narrow','shared-shadow','shared-nested']
    records={name:json.loads((root/name/'report.json').read_text()) for name in names}
    for report in records.values():evidence.validate(report)
    assert len({r['source_revision'] for r in records.values()})==1
    assert len({r['core_tools_built_from'] for r in records.values()})==1
    assert sum(r['reference_observations'] for r in records.values())==300
    assert sum(r['native_observations'] for r in records.values())==900
    assert records['explicit']['route']=='ordinary-explicit-reader-policy-controls-v1'
    assert records['original']['route']=='internal-retained-reader-loop-scope-v1'
    assert records['shared']['route']=='internal-shared-reader-loop-scope-v1'
    for suffix in ('narrow','shadow','nested'):
        assert records['original-'+suffix]['runs']==records['shared-'+suffix]['runs']
    assert records['original']['runs']==records['shared']['runs']==records['explicit']['runs']
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','surface/compiler','surface/tools',str(HERE.parent.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='matched-reader-terminal-size-v1',source_revision=pin,
        qualification_source=records['shared']['source_revision'],core_tools_built_from=records['shared']['core_tools_built_from'],
        source_dirty=False,commands=[],native=[],reference_observations=300,native_observations=900,
        default_admission=False,whole_agent_gate=False,
        scope='Fresh matched explicit/original/shared artifacts with identical compiler flags and qualified independent runtime receipts. Native size inventory only; no new execution, timing or complete deployment measurement.')
    def norm(s):return str(s).replace(str(root),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=target.with_suffix('.tmp');temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(target)
    def run(label,argv):
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=30)
        data['commands'].append(dict(label=label,argv=[norm(s) for s in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)));save()
        assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    save()
    try:
        for policy in ('keep','replace'):
            for strategy in ('inline','shared'):
                for entry in ('run','early'):
                    label=policy+'-'+strategy+'-'+entry;row=dict(policy=policy,strategy=strategy,entry=entry)
                    flags=[];compilers=[]
                    for variant in ('explicit','original','shared'):
                        prior={c['label']:c for c in records[variant]['commands']}
                        flags.append(prior[label+'-O2-build']['argv'][:3]);compilers.append(prior['compiler-version']['stdout'])
                        assert flags[-1]==['clang-18','-std=c11','-O2']
                        directory=root/variant/'native'/label;binary=directory/'O2'
                        sections=run(variant+'-'+label+'-sections',['size','-A','-d',binary])
                        sizes={f[0]:int(f[1]) for line in sections.splitlines() if len(f:=line.split())==3 and f[0].startswith('.') and f[1].isdigit()}
                        symbols=run(variant+'-'+label+'-symbols',['nm','-S','--size-sort',binary])
                        symbol=next(int(line.split()[1],16) for line in symbols.splitlines() if len(line.split())==4 and line.split()[3]=='vive_loop')
                        dynamic=run(variant+'-'+label+'-dependencies',['readelf','-d',binary])
                        row[variant]=dict(elf_bytes=binary.stat().st_size,c_bytes=(directory/'generated.c').stat().st_size,
                            text_bytes=sizes['.text'],export_bytes=symbol,needed=re.findall(r'\(NEEDED\).*?\[([^]]+)\]',dynamic))
                    assert flags[0]==flags[1]==flags[2] and compilers[0]==compilers[1]==compilers[2]
                    assert row['explicit']['needed']==row['original']['needed']==row['shared']['needed']
                    data['native'].append(row);save()
        assert len(data['native'])==8
        data['size_gate']=dict(no_regression_to_explicit=all(r['shared']['text_bytes']<=r['explicit']['text_bytes'] for r in data['native']),
            no_regression_to_original=all(r['shared']['text_bytes']<=r['original']['text_bytes'] for r in data['native']))
        data['status']='passed';save();print(json.dumps(dict(size_gate=data['size_gate'],native=data['native']),indent=2))
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
