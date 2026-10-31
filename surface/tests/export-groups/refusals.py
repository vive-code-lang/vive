#!/usr/bin/env python3
"""Run frozen real CLI refusal cases, preserving sources and existing outputs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--mode',choices=('candidate','normal'),default='candidate')
    parser.add_argument('--bundle',action='store_true')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    source=out/'input.vive';original=(HERE/'program.vive').read_text()
    fixture=json.loads((HERE/'rejections.json').read_text())
    data=dict(status='running',route='pure-export-group-refusals-v1',mode=args.mode,
        normal_group_admission=args.mode=='normal',source_revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        source_dirty=bool(subprocess.check_output(['git','status','--porcelain','--','surface/compiler','surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()),
        commands=[],cases=[])
    if args.bundle:
        assert args.mode=='normal'
        data['bundle_requested']=True
    assert not data['source_dirty']
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(case,destination,code):
        source.write_text(case.get('source',original));before=source.read_bytes()
        prefix=([sys.executable,ROOT/'surface/tools/export_groups.py'] if args.mode=='candidate' else [ROOT/'surface/vive','emit-core-exports'])
        argv=[*prefix,source,*(('--bundle',) if args.bundle else ()),'--output-dir',destination,
            *(v for e in case['entries'] for v in ('--entry',e)),*case.get('extra',[])]
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=30)
        data['commands'].append(dict(label=case['id'],argv=[norm(v) for v in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)))
        save();assert result.returncode==2 and not result.stdout and 'Traceback' not in result.stderr
        if code=='usage':assert 'usage:' in result.stderr
        else:
            reply=json.loads(result.stderr)
            assert reply['status']=='rejected-core-exports' and reply['profile']=='scalar-0' and reply['diagnostic']['code']==code
        assert source.read_bytes()==before
    save()
    try:
        for case in fixture['cases']:
            destination=out/('output-'+case['id']);run(case,destination,case['code']);assert not destination.exists()
            data['cases'].append(dict(id=case['id'],source_unchanged=True,output_absent=True))
        original_file=out/'existing-original';original_file.write_text('keep')
        for kind in fixture['existing_destinations']:
            destination=out/('existing-'+kind)
            if kind=='file':destination.write_text('keep')
            elif kind=='symlink':destination.symlink_to(original_file)
            else:
                destination.mkdir()
                if kind=='occupied-directory':(destination/'original').write_text('keep')
            run(dict(id='existing-'+kind,entries=['square']),destination,'S_OUTPUT_EXISTS')
            if kind=='file':assert destination.read_text()=='keep'
            elif kind=='symlink':assert destination.is_symlink() and destination.resolve()==original_file and original_file.read_text()=='keep'
            else:
                assert sorted(p.name for p in destination.iterdir())==(['original'] if kind=='occupied-directory' else [])
                if kind=='occupied-directory':assert (destination/'original').read_text()=='keep'
            data['cases'].append(dict(id='existing-'+kind,source_unchanged=True,existing_preserved=True))
        assert len(data['cases'])==16
        data['status']='passed';save();print('PASS:16 actual CLI refusals, unchanged sources and preserved destinations; '+args.mode)
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
