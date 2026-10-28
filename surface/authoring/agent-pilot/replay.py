"""Recheck retained accepted candidates on reconciled Core, without model calls."""
import argparse
import json
from pathlib import Path
import subprocess

from grader import HERE, ROOT, grade
from retain import expand


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record',type=Path,required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args = parser.parse_args()
    record = expand(json.loads(args.record.read_text()))['cohort']
    out = args.artifacts.resolve(); out.mkdir(parents=True,exist_ok=False)
    subprocess.run(['git','diff','--exit-code',args.core_tools_built_from,'--','core'],cwd=ROOT,check=True)
    report = dict(status='running',source=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
                  core_tools_built_from=args.core_tools_built_from,original_model_source=record['source'],
                  scope='Behavior replay only; original model costs and execution pins remain unchanged.',controls={})
    tasks = {task['id']:task for task in json.loads((HERE.parent/'tasks.json').read_text())['tasks']}
    try:
        for task in record['tasks']:
            if not task['accepted']: continue
            label = task['id']+'-'+task['language']
            observed = grade(tasks[task['id']],task['language'],task['attempts'][-1]['source'],out/label,args.lake)
            report['controls'][label] = observed
            assert observed['accepted'], (label,observed['feedback'])
            print(label+': passed',flush=True)
        report['status']='passed'
    except BaseException as error:
        report.update(status='failed',error=repr(error)); raise
    finally:
        (out/'replay.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
