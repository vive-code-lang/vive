"""Establish real Core admission and the current Surface restriction before edits."""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    env = dict(os.environ,PATH=str(Path(args.lake).parent)+os.pathsep+os.environ['PATH'])
    report = dict(status='running',freeze='a1f42e43',source=subprocess.check_output(
        ['git','rev-parse','HEAD'],text=True,cwd=ROOT).strip(),core_tools=args.core_tools_built_from,
        commands=[],providers={})
    def run(label,argv,expected=0):
        result = subprocess.run(list(map(str,argv)),cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=result.returncode,
                                       stdout=result.stdout,stderr=result.stderr))
        assert result.returncode==expected,(label,result.returncode,result.stderr)
        return result
    try:
        run('source-identity',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        for mode in ('ok','err','both'):
            provider = HERE/(mode+'.vive')
            run(mode+'-admit',[ROOT/'core/.lake/build/bin/vive','check',provider])
            interface=json.loads(run(mode+'-query',[ROOT/'surface/vive','core-api',provider,
                '--lake',args.lake,'--core-query','compiled']).stdout)
            rewrite=next(p for p in interface['procedures'] if p['name']=='rewrite')
            n=next(f for f in rewrite['formals'] if f['name']=='n')
            assert (n['entry'],n['ok'],n['err'])==(True,mode=='err',mode=='ok')
            refusal=run(mode+'-refuse',[ROOT/'surface/vive','emit-core-export',HERE.parent/'writeback/program.vive',
                '--core-library',provider,'--lake',args.lake,'--core-query','compiled','--entry','exits',
                '--output',out/(mode+'.vive')],2)
            assert 'each input word must remain present on both exits' in refusal.stderr
            report['providers'][mode]=dict(interface=interface,refusal=refusal.stderr)
        report['status']='passed'
    except BaseException as error:
        report.update(status='failed',error=repr(error));raise
    finally:
        (out/'baseline.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
