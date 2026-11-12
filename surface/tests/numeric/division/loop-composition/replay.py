#!/usr/bin/env python3
"""Informed loop composition: real CLI Reference and standalone O0 native output."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[5]
FREEZE='1f9de57dc'
PREFIX='surface/tests/numeric/division/loop-composition/'


def require(ok,message):
    if not ok:raise ValueError(message)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();out=args.output.resolve()
    require(not out.exists(),'preserve previous attempt; choose fresh output')
    out.mkdir(parents=True)
    report={'status':'running','freeze':FREEZE,'scope':'informed16 separate from original28math/6host; no new Corecontrol/theorem/cost claim',
            'commands':[],'observations':[],'counts':{'reference_cli':0,'native':0,'builds':0},'cleanup':{'logical_bytes':0,'files':0}}
    owned=[]
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def command(label,argv,expected=0):
        p=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=120)
        report['commands'].append({'label':label,'argv':list(map(str,argv)),'returncode':p.returncode,'stdout':p.stdout,'stderr':p.stderr});save()
        require(p.returncode==expected,label+' exit mismatch: '+p.stderr)
        return p.stdout
    try:
        report['head_start']=command('head-start',['git','rev-parse','HEAD']).strip()
        packet=json.loads(command('frozen-manual',['git','show',FREEZE+':'+PREFIX+'CASES.json']))
        (out/'CASES.json').write_text(json.dumps(packet,indent=2)+'\n')
        require(len(packet['cases'])==16,'manual cohort changed')
        for name in sorted({r['source'] for r in packet['cases']}):
            (out/name).write_text(command('frozen-'+name,['git','show',FREEZE+':'+PREFIX+name]))
        for row in packet['cases']:
            cli=[sys.executable,ROOT/'surface/vive'];inputs=json.dumps(row['inputs']);source=out/row['source']
            expected=row['expected'];status=0 if expected['status']=='ok' else 1
            actual=json.loads(command(row['id']+'-reference',cli+['run',source,'--entry','run','--inputs',inputs],status))
            require(actual==expected,row['id']+' manual Reference mismatch');report['counts']['reference_cli']+=1
            binary=out/(row['id']+'.bin');owned.append(binary)
            built=json.loads(command(row['id']+'-build',cli+['build',source,'--entry','run','--inputs',inputs,'--opt','0','--output',binary]))
            require(built['format']=='Core observation JSON executable','raw Core artifact protocol differs');report['counts']['builds']+=1
            raw=json.loads(command(row['id']+'-native',[binary]));words=[r['word'] for r in raw['rows'] if r.get('word') is not None]
            require(raw['status']==('ok' if status==0 else 'err'),row['id']+' native status')
            require(words==([expected['value']] if status==0 else []),row['id']+' native publication')
            report['counts']['native']+=1;report['observations'].append({'id':row['id'],'expected':expected,'reference':actual,'native':raw});save()
            report['cleanup']['logical_bytes']+=binary.stat().st_size;report['cleanup']['files']+=1;binary.unlink()
        report['head_end']=command('head-end',['git','rev-parse','HEAD']).strip()
        require(report['head_start']==report['head_end'],'qualification HEAD changed')
        report['status']='passed informed16 loop composition'
    except BaseException as error:
        report.update(status='failed',error=str(error));raise
    finally:
        for p in owned:
            if p.is_file():
                report['cleanup']['logical_bytes']+=p.stat().st_size;report['cleanup']['files']+=1;p.unlink()
        save()
    print(json.dumps({k:report[k] for k in ('status','counts','cleanup')}))


if __name__=='__main__':main()
