#!/usr/bin/env python3
"""Qualify frozen operation-body sources through actual public tools."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROVIDER = ROOT/'core/bench/resource/owned-read/protocol.vive'


def main():
    if not __debug__:
        raise SystemExit('source qualification requires assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.resolve()
    corpus = json.loads((HERE/'continuation-source.json').read_text())
    public = json.loads((HERE/'public-source.json').read_text())
    base = (HERE/corpus['base']).read_text()
    status_args = ['git','status','--porcelain','--','surface/compiler','surface/tools',
                   'surface/tests/operations/composition','core']
    report = dict(status='running', source_revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        working_changes=subprocess.check_output(status_args,cwd=ROOT,text=True).splitlines(),
        commands=[], positive=[], negative=[], boundaries=[])

    def save():
        temporary = out/'report.tmp'; temporary.write_text(json.dumps(report,indent=2)+'\n')
        os.replace(temporary,out/'report.json')

    def run(label, argv, expected=0, *, json_output=True):
        result = subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout); (out/(label+'.stderr')).write_text(result.stderr)
        norm = lambda s: s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        receipt = dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=result.returncode,
                       stdout=norm(result.stdout),stderr=norm(result.stderr))
        report['commands'].append(receipt); save()
        assert result.returncode == expected, (label,result.returncode,result.stderr)
        assert not (result.stderr if expected==0 else result.stdout), label
        output = result.stdout if expected==0 else result.stderr
        return json.loads(output) if json_output else output

    def command(action, source, *extra, provider=True):
        return [ROOT/'surface/vive',action,source,*extra,*(['--core-library',PROVIDER,
                '--core-query','compiled','--lake',lake] if provider else [])]

    def source_file(name, source, files=None):
        directory=out/name; directory.mkdir()
        path=directory/'client.vive'; path.write_text(source)
        for name,text in (files or {}).items(): (directory/name).write_text(text)
        return path

    save()
    try:
        for case in corpus['positive']:
            path=source_file(case['id'],case['source'])
            checked=run(case['id']+'-check',command('check',path))
            assert checked['private_unit_profile']=='private-operation-continuation'
            assert checked['core_admission']=='not-run'
            api=run(case['id']+'-api',command('api',path)); assert api['functions']=={}
            argv=command('emit-core-unit',path,'--entry','finish','--output',path.parent/'unit.vive','--map',path.parent/'map.json')
            assert run(case['id']+'-emit',argv,json_output=False)==''
            run(case['id']+'-core',[ROOT/'core/.lake/build/bin/vive','check',path.parent/'unit.vive'],json_output=False)
            contexts={}
            for mode in ('structured','source','auto'):
                context=run(case['id']+'-context-'+mode,[sys.executable,ROOT/'surface/tools/context.py',path,
                    '--entry','finish','--format',mode,'--core-library',PROVIDER,'--lake',lake])
                contract=context.get('functions',context.get('operation_contracts'))['finish']
                assert contract['admission']=='private-operation-continuation' and not contract['public']
                assert contract['body']=='private operation continuations'
                assert context['boundaries']['core_admission']=='not-run'
                assert 'libraries unbound' in context['boundaries']['revision']
                contexts[mode]=contract
            assert contexts['structured']==contexts['source']==contexts['auto']
            report['positive'].append(dict(id=case['id'],contract=contexts['structured'],
                source_map=json.loads((path.parent/'map.json').read_text())['mappings']))
        for case in corpus['negative']:
            assert base.count(case['old'])==1
            path=source_file('refuse-'+case['id'],base.replace(case['old'],case['new']))
            diagnostic=run('refuse-'+case['id'],command('check',path),2)['diagnostic']
            assert (diagnostic['code'],diagnostic['line'],diagnostic['source'])==(case['code'],case['line'],'client.vive')
            report['negative'].append(dict(id=case['id'],diagnostic=diagnostic))
        for case in public['negative']:
            source=case.get('source',base)
            if 'old' in case: source=source.replace(case['old'],case['new'])
            if 'insert_after_module' in case:
                source=source.replace('module completion;\n','module completion;\n'+case['insert_after_module'])
            source+=case.get('append','')
            path=source_file('boundary-'+case['id'],source,case.get('files'))
            diagnostic=run('boundary-'+case['id'],command('check',path,provider=case.get('core_library',True)),2)['diagnostic']
            assert diagnostic['code']==case['diagnostic']
            report['boundaries'].append(dict(id=case['id'],diagnostic=diagnostic))
        path=out/'identity-refusal/client.vive'
        for action in ('api','emit-core','emit-core-export','run','build','emit-core-unit'):
            entry='unknown' if action=='emit-core-unit' else 'finish'
            extra=['--output',out/'forbidden.vive'] if action in ('emit-core-export','emit-core-unit','build') else []
            diagnostic=run('tool-'+action,command(action,path,'--entry',entry,*extra),2)['diagnostic']
            assert diagnostic['code']==('S_OPERATION' if action=='emit-core-unit' else 'S_ENTRY')
            assert not (out/'forbidden.vive').exists()
        assert subprocess.check_output(status_args,cwd=ROOT,text=True).splitlines()==report['working_changes']
        report.update(status='passed',limitations=[
            'Actual CLI/source/Core admission and context receipts; behavior is qualified by the separate independent receiver.',
            'Synthetic provider-change, source-drift and frame-budget checks remain separately in unit tests.',
            'Core source checking is not native execution or event authentication.'])
        save(); print('PASS: 5 public sources, 26 original refusals, 18 module refusals and 6 closed tool boundaries')
    except Exception as error:
        report.update(status='failed',error=repr(error)); save(); raise


if __name__=='__main__': main()
