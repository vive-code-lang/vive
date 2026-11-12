#!/usr/bin/env python3
"""Replay the independently frozen incoming-pair direction policy serially."""
import argparse
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[4]
CORE = ROOT / 'core'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

RUST = r'''#![allow(dead_code)]
mod generated { include!("observed.rs"); }
use std::cell::RefCell;
thread_local! {static EVENTS: RefCell<Vec<&'static str>> = const {RefCell::new(Vec::new())};}
fn record(event: &'static str) {EVENTS.with(|x|x.borrow_mut().push(event));}
fn take()->Vec<&'static str> {EVENTS.with(|x|std::mem::take(&mut *x.borrow_mut()))}
struct Condition {fields:Vec<String>,desc:bool}
struct IndexField {name:String,desc:bool}
struct Order {conditions:Vec<Condition>}
struct Index {fields:Vec<IndexField>}
struct Binding;
impl generated::Host for Binding {
    type Condition=Condition; type IndexField=IndexField;
    fn condition_fields<'call>(x:&'call Condition)->&'call [String] {record("Condition.fields"); &x.fields}
    fn condition_desc<'call>(x:&'call Condition)->bool {record("Condition.desc"); x.desc}
    fn indexfield_name<'call>(x:&'call IndexField)->&'call str {record("IndexField.name"); &x.name}
    fn indexfield_desc<'call>(x:&'call IndexField)->bool {record("IndexField.desc"); x.desc}
}
fn main() {
    let cases=&[@CASES@];
    for &(first,second) in cases {
        let order=Order{conditions:vec![Condition{fields:vec!["a".to_owned()],desc:first}]};
        let index=Index{fields:vec![IndexField{name:"a".to_owned(),desc:second}]};
        let condition=&order.conditions[0];let indexed=&index.fields[0];
        let safe=generated::evaluate::<Binding>(condition,indexed);let safe_trace=take();
        let (raw_ok,word)=generated::observe_raw::<Binding>(condition,indexed);let raw_trace=take();
        let unchanged=condition.desc==first&&indexed.desc==second&&condition.fields==["a"]&&indexed.name=="a";
        println!("{{\"safe\":{{\"ok\":{},\"value\":{}}},\"raw\":{{\"ok\":{},\"word\":{}}},\"safe_trace\":{:?},\"raw_trace\":{:?},\"unchanged_projected_input\":{}}}",
            safe.is_some(),safe.map_or("null".to_owned(),|x|x.to_string()),raw_ok,word,safe_trace,raw_trace,unchanged);
    }
}
'''
COMPANION = r'''
pub fn observe_raw<'call,H:Host>(a:&'call H::Condition,b:&'call H::IndexField)->(bool,u64)
where H::Condition:'call,H::IndexField:'call {
    let out=unsafe {entry(host_api::<H>(),a as *const _ as *const u8,b as *const _ as *const u8)};
    (out.ok,out.f2)
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    args=parser.parse_args();out=args.output.resolve();lake=args.lake.resolve(strict=True)
    require(out.is_relative_to(Path('/tmp')) and out!=Path('/tmp') and not out.exists(),'choose fresh dedicated /tmp output')
    out.mkdir();report={'status':'running','freeze':'29f3751c1','units':[],'commands':[],'counts':{'reference':0,'native_safe':0,'native_raw':0,'builds':0}}
    owned=[]
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def command(label,argv,cwd=ROOT):
        argv=list(map(str,argv));p=run_process(argv,cwd=cwd,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        report['commands'].append({'label':label,'argv':argv,'returncode':p.returncode});save()
        require(p.returncode==0,label+' failed; original stdout/stderr retained')
        return p.stdout
    cases=json.loads((HERE/'CASES.json').read_text())['behaviors']
    try:
        report['start_head']=command('start-head',['git','rev-parse','HEAD']).strip()
        report['working_changes']=command('working-changes',['git','status','--short'])
        for kind,style in [('direct-core','authored'),('accessor','inline'),('accessor','shared'),('candidate','inline'),('candidate','shared')]:
            identity=kind+'-'+style;directory=out/identity;directory.mkdir();source=HERE/'direct-core.vive';proc='core_run'
            if kind!='direct-core':
                source=directory/'generated.vive';proc='surface_export'
                options=['--core-library',HERE/'provider.vive','--core-query','compiled','--lake',lake]
                command(identity+'-check',[sys.executable,ROOT/'surface/vive','check',HERE/(kind+'.vive'),*options])
                command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',HERE/(kind+'.vive'),'--entry','run',*options])
                command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',HERE/(kind+'.vive'),'--entry','run','--calls',style,'--output',source,*options])
            command(identity+'-core',[CORE/'.lake/build/bin/vive','check',source])
            tape=[]
            for row in cases:
                tape.append({'id':row['id'],'procedure':proc,'inputs':[
                    {'kind':'record','name':'Condition','fields':[{'kind':'slice','items':[{'kind':'text','value':v} for v in row['condition']['fields']]},{'kind':'boolean','value':row['condition']['desc']}]},
                    {'kind':'record','name':'IndexField','fields':[{'kind':'text','value':row['indexed']['name']},{'kind':'boolean','value':row['indexed']['desc']}]}]})
            (directory/'inputs.json').write_text(json.dumps(tape,indent=2)+'\n')
            actual=json.loads(command(identity+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,directory/'inputs.json'],CORE))
            expected=[dict(id=r['id'],ok=True,words=[r['expected']['value']],fault=None,allocations=0,owners_created=0,owners_released=[],elements_held=0,byte_regions=[[97],[97]]) for r in cases]
            unit={'kind':kind,'style':style,'reference':actual,'expected_reference':expected,'native':[]};report['units'].append(unit);save()
            require(actual==expected,identity+' Reference differs from frozen rows');report['counts']['reference']+=len(cases)
            command(identity+'-bind',[CORE/'.lake/build/bin/nativeC','bind-rust',source,directory,proc,'vive_policy_worker'])
            original=(directory/'vive_policy_worker.rs').read_text();tail='}\npub use self::binding::evaluate;'
            require('fn entry(api: *const HostApi, x0: *const u8, x1: *const u8) -> Output;' in original,'review two-root raw signature')
            require('f2: u64,' in original and original.count(tail)==1,'review two-root by-value result carrier')
            (directory/'observed.rs').write_text(original.replace(tail,COMPANION+'}\npub use self::binding::{evaluate,observe_raw};'))
            literal=','.join('('+str(r['condition']['desc']).lower()+','+str(r['indexed']['desc']).lower()+')' for r in cases)
            (directory/'observer.rs').write_text(RUST.replace('@CASES@',literal))
            for level in ['0','3']:
                obj=directory/('O'+level+'.o');binary=directory/('O'+level+'.bin');owned.extend([obj,binary])
                command(identity+'-c'+level,[shutil.which('clang'),'-std=c11','-O'+level,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',directory/'vive_policy_worker.c','-o',obj])
                command(identity+'-rust'+level,[shutil.which('rustc'),'--edition=2021','-Dwarnings','-C','opt-level='+level,directory/'observer.rs','-C','link-arg='+str(obj),'-o',binary]);report['counts']['builds']+=1
                observations=[json.loads(s) for s in command(identity+'-native'+level,[binary]).splitlines()]
                expected=[dict(**r['expected_native'],safe_trace=r['expected_callback_trace'],raw_trace=r['expected_callback_trace'],unchanged_projected_input=True) for r in cases]
                unit['native'].append({'mode':'O'+level,'actual':observations,'expected':expected});save()
                require(observations==expected,identity+' native differs from frozen rows')
                report['counts']['native_safe']+=len(cases);report['counts']['native_raw']+=len(cases)
        report['status']='passed';report['end_head']=command('end-head',['git','rev-parse','HEAD']).strip()
    except BaseException as error:
        report['status']='failed';report['error']=str(error);raise
    finally:
        # Every owned compiler/application invocation above is synchronously reaped.
        report['cleanup']={'logical_bytes_removed':sum(p.stat().st_size for p in owned if p.is_file()),'removed':[]}
        for p in owned:
            if p.is_file():p.unlink();report['cleanup']['removed'].append(str(p))
        save()
    print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup':report['cleanup']['logical_bytes_removed']}))


if __name__=='__main__':main()
