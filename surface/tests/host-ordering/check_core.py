"""Replay frozen host values through actual Core, without admitting Surface types."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT/'core'
sys.path.insert(0,str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(actual, expected, message):
    require(json.dumps(actual,sort_keys=True)==json.dumps(expected,sort_keys=True),message)


def host_order(order):
    return dict(kind='record',name='Order',fields=[dict(kind='slice',items=[
        dict(kind='record',name='Condition',fields=[dict(kind='slice',items=[
            dict(kind='text',value=s) for s in c['fields']]),dict(kind='boolean',value=c['desc'])])
        for c in order['conditions']])])


def host_index(index):
    return dict(kind='record',name='Index',fields=[dict(kind='slice',items=[
        dict(kind='record',name='IndexField',fields=[dict(kind='text',value=f['name']),
             dict(kind='boolean',value=f['desc'])]) for f in index['fields']])])


def text_regions(inputs):
    result=[]
    def walk(value):
        if value['kind']=='text':
            result.append(list(value['value'].encode('utf-8')))
        for child in value.get('fields',value.get('items',[])):
            walk(child)
    for value in inputs:
        walk(value)
    return result


def check_declaration(interface,name,capture=False,ordering=False):
    rows=[p for p in interface['procedures'] if p['name']==name]
    require(len(rows)==1,'missing/ambiguous host entry')
    proc=rows[0]
    require(not proc['params'] and not proc['keyParams'] and not proc['orderParams'], 'unexpected generic host entry')
    expected=[({'kind':'host-record','name':'Order'},True,True,True)]
    if ordering:
        expected.append(({'kind':'host-record','name':'Index'},True,True,True))
    expected += [({'kind':'word'},False,True,not capture)]*(2 if capture else 1)
    same([(f['ty'],f['entry'],f['ok'],f['err']) for f in proc['formals']],expected,
         'host entry kinds/exit masks differ from frozen control')
    for f in proc['formals'][:2 if ordering else 1]:
        require(f.get('valueInput') is True and f.get('loanFrom') is None,'host root lost retained value-input contract')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.resolve()
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
    revision=git('rev-parse','HEAD')
    report=dict(status='running',source_revision=revision,core_tools_built_from=git('rev-parse',args.core_tools_built_from),
        commands=[],subjects=[],provider_admissions=0,reference_observations=0,source_execution=False,native_execution=False,
        limits='Finite checked Core host values and internal-error capture only. No Source host admission,nativeRust execution,lifetime/purity proof or performance claim.')
    def norm(value):
        return str(value).replace(str(out),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        p=out/'report.tmp';p.write_text(norm(json.dumps(report,indent=2))+'\n');p.replace(out/'report.json')
    def unchanged():
        require(git('rev-parse','HEAD')==revision,'HEAD changed during host-control replay')
        require(not git('status','--porcelain','--','core',str(HERE.relative_to(ROOT)),
                        'surface/tests/cross_layer/processes.py'),'guarded host-control source dirty')
    def run(label,argv,cwd=ROOT):
        try:
            p=run_process(argv,cwd=cwd,timeout=180)
        except BaseException as error:
            report['commands'].append(dict(label=label,argv=list(map(norm,argv)),outcome=type(error).__name__,
                stdout=norm(getattr(error,'stdout','') or ''),stderr=norm(getattr(error,'stderr','') or '')))
            save();raise
        report['commands'].append(dict(label=label,argv=list(map(norm,argv)),returncode=p.returncode,stdout=norm(p.stdout),stderr=norm(p.stderr)));save()
        require(p.returncode==0 and not p.stderr,label+': '+p.stderr)
        return p.stdout
    save()
    try:
        unchanged();require(not git('diff',report['core_tools_built_from'],revision,'--','core'),'Core differs from actual tool build')
        for freeze,name in [('4dcb3af2d','behavior.json'),('794c15428','provider-cases.json')]:
            path=HERE/name
            require(subprocess.check_output(['git','show',freeze+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT)==path.read_bytes(),'changed host behavior freeze')
        behavior=json.loads((HERE/'behavior.json').read_text());controls=json.loads((HERE/'provider-cases.json').read_text())
        require(len(behavior['cases'])==36 and len(controls['cases'])==12,'host corpus coverage changed')
        run('lean-version',[lake,'env','lean','--version'],CORE)
        providers={'ordering':CORE/'bench/defradb-ordering/host.vive','provider':HERE/'provider.vive','capture':HERE/'capture.vive'}
        for name,path in providers.items():
            require(run(name+'-admit',[CORE/'.lake/build/bin/vive','check',path]).startswith('checked '),'missing actual Core admission')
            report['provider_admissions']+=1
            interface=json.loads(run(name+'-declarations',[CORE/'.lake/build/bin/declarations',path]))
            names=['ordering_host'] if name=='ordering' else [p['name'] for p in controls['procedures']]
            for proc in names:
                check_declaration(interface,('capture_'+proc) if name=='capture' else proc,
                                  capture=name=='capture',ordering=name=='ordering')
            cases=behavior['cases'] if name=='ordering' else controls['cases']
            rows=[];expected=[]
            for case in cases:
                inputs=[host_order(case['order'])]
                if name=='ordering':
                    inputs.append(host_index(case['index']))
                    want=dict(ok=case['expected']['ok'],words=[case['expected']['code']])
                    procedure='ordering_host'
                else:
                    want=case['checked_capture' if name=='capture' else 'public_host']
                    procedure=('capture_' if name=='capture' else '')+case['procedure']
                rows.append(dict(id=case['id'],procedure=procedure,inputs=inputs))
                expected.append(dict(id=case['id'],**want,fault=None,allocations=0,owners_created=0,
                                     owners_released=[],elements_held=0,byte_regions=text_regions(inputs)))
            require(len({r['id'] for r in rows})==len(rows),'duplicate host case')
            tape=out/(name+'-inputs.json');tape.write_text(json.dumps(rows)+'\n')
            actual=json.loads(run(name+'-reference',[lake,'env','lean','--run',HERE/'HostReference.lean',path,tape],CORE))
            same(actual,expected,name+': actual host observations differ from literal contract')
            report['subjects'].append(dict(name=name,inputs=rows,actual=actual,expected=expected,declarations=interface))
            report['reference_observations']+=len(rows);unchanged();save()
        require(report['reference_observations']==60 and report['provider_admissions']==3,'incomplete host-control coverage')
        unchanged();report['status']='passed-Core-host-controls-only';save();print('PASS:36 ordering/12 direct/12 captured Core host observations;no Source/native execution')
    except BaseException as error:
        report.update(status='failed',error=str(error));save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            raise
        print('FAIL:',error,file=sys.stderr);return 1
    return 0


if __name__=='__main__':
    raise SystemExit(main())
