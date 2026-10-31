#!/usr/bin/env python3
"""Regenerate word/byte Source clients and compare their qualified Core and C."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
byte_evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.source_evidence')
word_evidence=importlib.import_module('surface.tests.libraries.multi-output.evidence')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--word-artifacts',type=Path,required=True)
    p.add_argument('--byte-artifacts',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    core=ROOT/'core'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='word-byte-source-core-reconciliation-v1',source_revision=pin,
        core_tools_built_from=built,source_dirty=False,runtime_reexecuted=False,commands=[],prior=[],
        emissions=0,admissions=0,exact_core=0,exact_c=0,declarations=0)
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,emission=False):
        actual=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180)
        row=dict(label=label,argv=[norm(s) for s in argv],exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        for kind,old_path,evidence in [('word',args.word_artifacts.resolve(),word_evidence),
                ('byte',args.byte_artifacts.resolve(),byte_evidence)]:
            prior=evidence.expand(json.loads((old_path/'report.json').read_text()));evidence.validate(prior)
            data['prior'].append(dict(kind=kind,source=prior['source_revision'],core_tools=prior['core_tools_built_from']))
            commands={row['label']:row for row in prior['commands']}
            originals={row['subject']:row for row in prior['surface']}
            provider=HERE.parents[1]/'multi-output/provider.vive' if kind=='word' else ROOT/'ports/ffmpeg/av1_obu/header.vive'
            # The ordinary-word regression deliberately regenerates Source after
            # byte hooks were added, then compares independent retained artifacts.
            interface=out/(kind+'-interface.json')
            queried=run(kind+'-declarations',[core/'.lake/build/bin/declarations',provider])
            assert json.loads(queried)==json.loads(commands['declarations']['stdout'])
            interface.write_text(queried);data['declarations']+=1
            for label,old in originals.items():
                directory=out/(kind+'-'+label);directory.mkdir()
                program=directory/'program.vive'
                argv=[v.replace('$RUNS',str(out)).replace('$VIVE_ROOT',str(ROOT)) for v in commands[label+'-emit']['argv']]
                argv[argv.index('--interface')+1]=str(interface)
                argv[argv.index('--output')+1]=str(program)
                receipt=json.loads(run(kind+'-'+label+'-emit',argv))
                assert receipt=={k:v for k,v in old.items() if k!='subject'}
                assert program.read_bytes()==(old_path/label/'program.vive').read_bytes()
                data['commands'][-1]['exact_qualified_core']=True
                data['emissions']+=1;data['exact_core']+=1
                run(kind+'-'+label+'-check',[core/'.lake/build/bin/vive','check',program]);data['admissions']+=1
                symbol='vive_outcome' if kind=='word' else 'vive_window' if old['entry']=='window' else 'vive_source'
                c=run(kind+'-'+label+'-export',[core/'.lake/build/bin/nativeC','export',program,'surface_export',symbol],True)
                assert c.encode()==(old_path/label/'generated.c').read_bytes()
                assert len(c.encode())==commands[label+'-export']['stdout_bytes']
                data['commands'][-1]['exact_qualified_c']=True;data['exact_c']+=1
                save()
        assert all(data[k]==66 for k in ('emissions','admissions','exact_core','exact_c')) and data['declarations']==2
        data['status']='passed';save()
        print('PASS:66 exact Source/Core emissions,66 admissions,66 exact C exports,2 queries; no runtime replay')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
