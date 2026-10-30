#!/usr/bin/env python3
"""Re-admit prior programs and compare retained C after a reviewed Core merge."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parents[5]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--qualification-artifacts',type=Path,required=True)
    p.add_argument('--edit-artifacts',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    data=dict(status='running',source_revision=pin,core_tools_built_from=built,source_dirty=bool(
        subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',
            str(Path(__file__).relative_to(ROOT))],cwd=ROOT,text=True).strip()),
        scope='Fresh Core admission and byte-identical retained C after reviewed checker/stdlib changes. Historical native executions keep their original pins; this receiver does not execute them.',
        commands=[],admissions=0,exact_c=0,prior=[])
    assert not data['source_dirty']
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(args.qualification_artifacts.resolve()),'$QUALIFICATION_RUNS').replace(
        str(args.edit_artifacts.resolve()),'$EDIT_RUNS').replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv):
        result=subprocess.run(argv,cwd=ROOT,capture_output=True,timeout=180)
        data['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            stdout_bytes=len(result.stdout),stderr=norm(result.stderr.decode())));save()
        assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    save()
    try:
        for kind,root in [('qualification',args.qualification_artifacts.resolve()),('edits',args.edit_artifacts.resolve())]:
            old=json.loads((root/'report.json').read_text());assert old['status']=='passed'
            data['prior'].append(dict(kind=kind,source=old['source_revision'],core_tools=old['core_tools_built_from']))
            assert not subprocess.check_output(['git','diff',old['source_revision'],pin,'--',
                'surface/compiler','surface/tools'],cwd=ROOT,text=True).strip()
            def argv(values):return [s.replace('$RUNS',str(root)).replace('$VIVE_ROOT',str(ROOT)) for s in values]
            for command in old['commands']:
                if command['argv'][:2]==['$VIVE_ROOT/core/.lake/build/bin/vive','check']:
                    run(kind+'-'+command['label'],argv(command['argv']));data['admissions']+=1
            for command in old['commands']:
                if command['argv'][0]!='$VIVE_ROOT/core/.lake/build/bin/nativeC':continue
                values=argv(command['argv']);program=Path(values[2]);retained=program.parent/'generated.c'
                # The edit receiver deliberately replaces this C file between
                # stages; only its retained after image permits exact comparison.
                if kind=='edits' and program.stem!='after':continue
                actual=run(kind+'-'+command['label'],values)
                assert actual==retained.read_bytes(),(kind,program)
                data['exact_c']+=1
        assert data['admissions']==144 and data['exact_c']==16
        data['status']='passed';save();print('PASS: 144 Core admissions / 16 byte-identical retained C exports')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
