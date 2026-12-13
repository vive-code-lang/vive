#!/usr/bin/env python3
"""Replay frozen lifecycle expectations against hand-authored Core and real files."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from model import source as model_source

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT/'core'
PROVIDER = CORE/'examples/resource/cursor.vive'
NATIVE = CORE/'.lake/build/bin/nativeC'
CHECKER = CORE/'.lake/build/bin/vive'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    args = parser.parse_args()
    report = {'status':'running','passed':False,'source_language':'Core','generated_from_surface':False,
              'cases':[],'rejections':[],'reference_model':[],'oracle_freeze_commit':'8cf1f1a'}
    args.report.parent.mkdir(parents=True,exist_ok=True)
    def save():
        temp=args.report.with_suffix('.json.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label, argv, exit_code=0):
        result=subprocess.run([str(x) for x in argv],cwd=ROOT,capture_output=True,text=True,timeout=120)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        if result.returncode!=exit_code:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-2000:]}')
        return result
    def export(source, entry, label):
        c=out/(label+'.c')
        c.write_text(run(label,[NATIVE,'export',source,entry,'vive_'+entry,
                               '--trust-foreign-module',PROVIDER]).stdout)
        return c
    def execute(binary, case, label):
        values=case['inputs'] + ([0,0] if case['entry']=='retry' else [])
        control=case['controls']
        raw=run(label,[binary,case['entry'],data,*values,
                       control.get('fail_open',0),control.get('fail_close',0),control.get('try_refuse',0)])
        return json.loads(raw.stdout)
    save()
    try:
        out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
        provider_import=os.path.relpath(PROVIDER,out)
        cc=shutil.which(args.cc) if args.cc else None
        if not cc: raise RuntimeError('C compiler required; no skipped stage may pass')
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),
            compiler=run('compiler',[cc,'--version']).stdout.splitlines()[0],
            source_paths=['surface/tests/resources/','core/examples/resource/cursor.vive'],
            compile_profiles={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']})
        corpus=json.loads((HERE/'cases.json').read_text())
        data=out/'input.bin';data.write_bytes(bytes(corpus['file_bytes']))
        source=HERE/'pair.vive'
        run('source-admission',[CHECKER,'check',source])
        for grant in (None,source):
            label='ungranted' if grant is None else 'wrong-module-grant'
            command=[NATIVE,'export',source,'pair','vive_pair']
            if grant: command+=['--trust-foreign-module',grant]
            refusal=run(label,command,1)
            assert not refusal.stdout and 'requires host trust for declaring module' in refusal.stderr
            report['rejections'].append({'id':label,'status':'rejected-before-native-code'})
        refusal=run('foreign-reference',[NATIVE,'reference',source,'pair',0,1,1,1],1)
        assert 'foreign' in refusal.stderr.lower()
        report['reference']='foreign execution rejected as required; not a successful reference replay'
        candidates={
            'retry-consumed-close':('''call cursor_destroy cursor else again
  return ok
again:
  call cursor_destroy cursor else refused
  return ok
refused:
  return err''','not definitely live'),
            'drop-live-resource':('drop cursor\n  return ok','no implicit disposer'),
            'lose-refused-close-owner':('''call cursor_try_destroy cursor else abandoned
  return ok
abandoned:
  return err''','must be vacant'),
            'unpack-foreign-resource':('locals handle:word\n  unpack cursor handle\n  drop handle\n  return ok','private'),
        }
        for name,(body,diagnostic) in candidates.items():
            candidate=out/(name+'.vive')
            candidate.write_text(f'import "{provider_import}" (Cursor, cursor_destroy, cursor_try_destroy)\nproc invalid in cursor:Cursor ok - err -\n  {body}\nend\n')
            rejected=run(name,[CHECKER,'check',candidate],1)
            assert diagnostic in rejected.stderr, rejected.stderr
            report['rejections'].append({'id':name,'status':'rejected','required_diagnostic':diagnostic})
        for case in corpus['cases']:
            directory=out/('model-'+case['id']);directory.mkdir()
            provider=directory/'cursor-model.vive';provider.write_text(model_source(corpus['file_bytes'],case))
            client=directory/'client.vive'
            client.write_text(source.read_text().replace('../../../core/examples/resource/cursor.vive','cursor-model.vive'))
            raw=json.loads(run('model-'+case['id'],[NATIVE,'reference',client,case['entry'],*case['inputs']]).stdout)
            wanted={'status':case['expected']['status'],'result':case['expected']['value']}
            assert raw==wanted, (case['id'],raw,wanted)
            report['reference_model'].append({'id':case['id'],'expected':wanted,'observed':raw})
        save()
        units=[export(source,entry,'export-'+entry) for entry in ('pair','retry')]
        for profile,flags in report['compile_profiles'].items():
            binary=out/profile
            run('compile-'+profile,[cc,'-std=c11',*flags,'-I',CORE/'runtime',*units,HERE/'adapter.c','-o',binary])
            for case in corpus['cases']:
                actual=execute(binary,case,profile+'-'+case['id'])
                assert actual==case['expected'], (profile,case['id'],actual,case['expected'])
                report['cases'].append({'id':case['id'],'profile':profile,'expected':case['expected'],'observed':actual})
            save()
        # A later input-sensitivity control, separate from the frozen corpus:
        # both actual file input and the checked model must observe 12 + 23.
        directory=out/'input-sensitivity';directory.mkdir()
        altered=[12,*corpus['file_bytes'][1:]]
        (directory/'cursor-model.vive').write_text(model_source(altered,corpus['cases'][0]))
        client=directory/'client.vive'
        client.write_text(source.read_text().replace('../../../core/examples/resource/cursor.vive','cursor-model.vive'))
        reference=json.loads(run('input-sensitivity-reference',[NATIVE,'reference',client,'pair',0,1,1,1]).stdout)
        assert reference=={'status':'ok','result':35}
        try:
            data.write_bytes(bytes(altered))
            observed=execute(out/'O2',corpus['cases'][0],'input-sensitivity-native')
            assert observed=={'status':'ok','value':35,'events':['open:1','open:2','read:1:12','read:2:23','close:2:ok','close:1:ok'],'live':0}
        finally:
            data.write_bytes(bytes(corpus['file_bytes']))
        report['input_sensitivity']={'selected_after_initial_corpus':True,'reference':reference,'native':observed}
        # Same custody, deliberately different order: the trace oracle must notice.
        mutant=out/'wrong-order.vive'
        original=source.read_text().replace('../../../core/examples/resource/cursor.vive',provider_import)
        old='call cursor_destroy b else release_a\n  call cursor_destroy a else refused'
        new='call cursor_destroy a else only_b\n  call cursor_destroy b else refused'
        assert old in original
        changed=original.replace(old,new).replace('release_b:\n', 'only_b:\n  call cursor_destroy b -> refused refused\nrelease_b:\n',1)
        mutant.write_text(changed)
        run('mutant-admission',[CHECKER,'check',mutant])
        mutation=export(mutant,'pair','mutant')
        binary=out/'mutant'
        run('compile-mutant',[cc,'-std=c11','-O2','-I',CORE/'runtime',mutation,units[1],HERE/'adapter.c','-o',binary])
        actual=execute(binary,corpus['cases'][0],'mutant-observation')
        wanted=corpus['cases'][0]['expected']
        assert actual['status']==wanted['status'] and actual['value']==wanted['value'] and actual['live']==0
        assert actual['events']!=wanted['events']
        report['mutation']={'id':'reversed-finalizer-order','admitted_by_core':True,'detected':True,
                            'observed':actual,'expected':wanted}
        report.update(status='passed',passed=True,limitations=[
            'Hand-authored Core control: no generated Surface/resource connector is established.',
            'Real read-only files with controlled acquisition and post-consumption close failures; no specific OS failure claim.',
            'The adapter implements and reports external effects; its truthfulness remains trusted.',
            'Reference execution rejects foreign calls; native traces are compared with frozen literal expectations.',
            'A checked finite-script model substitutes only the provider import and compares scalar outcomes; native adapter traces separately check finalization order/count.',
            'The model requires distinct acquisition offsets in each bounded script; it is not a general OS or foreign-provider model.',
            'No concurrency, cancellation, transaction or SSH implementation claim.',
            'Git base alone does not attest a compiler executable or uncommitted source.'])
        save();print(f'PASS: {len(report["reference_model"])} checked model outcomes, {len(report["cases"])} native observations, six rejections and detected order mutation');return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':
    raise SystemExit(main())
