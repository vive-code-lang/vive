#!/usr/bin/env python3
"""Compare a rebuilt Core renderer with the exact C inputs already qualified."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[4]
CORE = ROOT/'core'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args(); raw=args.raw.resolve()
    report=dict(status='running',core_tools_built_from=args.core_tools_built_from,commands=[],comparisons=[])
    def save(): args.report.write_text(json.dumps(report,indent=2)+'\n')
    def state():
        subprocess.run(['git','diff','--exit-code','HEAD','--'],cwd=ROOT,check=True,capture_output=True)
        return subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    def run(label, argv, artifact=False):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,text=True,capture_output=True,timeout=180)
        report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=result.returncode,
            stdout_bytes=len(result.stdout.encode()),stderr=result.stderr,
            stdout='Compared generated C remains outside Git' if artifact else result.stdout))
        save();assert result.returncode==0,(label,result.stderr[-1000:])
        return result.stdout
    try:
        report['source_start']=state()
        run('tool-source',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        run('surface-runtime-and-library-source',['git','diff','--exit-code','7d5a76c4','--',
            '../surface/compiler','runtime','std'])
        interface=run('provider-query',[CORE/'.lake/build/bin/declarations',CORE/'std/owned_vector.vive'])
        assert interface==(raw/'forgery-2/interface.stdout').read_text()
        report['provider_interface_equal']=True
        jobs=[]
        for cc in ('clang','gcc'):
            name='vector-'+cc+'-1'
            record=json.loads((raw/(name+'.json')).read_text())
            assert record['status']=='passed'
            for command in record['commands']:
                if command['label'].endswith('-export'):
                    jobs.append((name+'/'+command['label'],command['argv'],raw/name/(command['label']+'.stdout'),
                                 raw/name/command['label'].removesuffix('-export')/'unit.c'))
        for mode in ('inline','shared'):
            folder=raw/'peer-replay-2'/mode
            jobs.append(('peer/'+mode,[CORE/'.lake/build/bin/nativeC','export',folder/'lowered.vive',
                'surface_export','vive_vector'],folder/'unit.c',folder/'unit.c'))
            folder=raw/'forgery-2'/mode
            jobs.append(('forgery/'+mode,[CORE/'.lake/build/bin/nativeC','export',folder/'lowered.vive',
                'surface_export','vive_forged'],raw/'forgery-2'/(mode+'-export.stdout'),folder/'unit.c'))
        for label,argv,original,compiled_input in jobs:
            assert original.read_bytes()==compiled_input.read_bytes(),label
            run(label+'-admit',[CORE/'.lake/build/bin/vive','check',argv[2]])
            current=run(label,argv,artifact=True)
            assert current==original.read_text(),label
            report['comparisons'].append(dict(label=label,equal=True,bytes=len(current.encode())));save()
        assert len(report['comparisons'])==44
        report['source_end']=state();assert report['source_start']==report['source_end']
        report.update(status='passed',limits='Rendered C and unchanged Surface/runtime/stdlib source comparison only; prior native executions retain their original pins. No new timing or binary execution claim.')
    except Exception as error:
        report.update(status='failed',error=str(error));raise
    finally: save()


if __name__=='__main__': main()
