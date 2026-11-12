#!/usr/bin/env python3
"""Serial finite host-field replay; frozen inputs, by-value ABI adoption explicit."""
import argparse
import difflib
import json
import os
from pathlib import Path
import shutil
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
HERE = ROOT / 'surface/tests/host-fields'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

FREEZE = '0c1107573'
SYMBOL = 'vive_host_fields_worker'
LAKE = None


def require(test, message):
    if not test:
        raise ValueError(message)


def equal(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            message + '\nactual=' + json.dumps(actual, sort_keys=True) + '\nexpected=' + json.dumps(expected, sort_keys=True))


RUST = r'''#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]
use std::cell::Cell;
mod generated { include!("generated-observed.rs"); }
#[derive(Clone,Copy)]
struct Event { kind:u8, value:u64 }
struct Row {
    value:u64, ready:bool, dynamic:bool, sequence:[u64;2],
    cursor:Cell<usize>, count:Cell<usize>, events:Cell<[Event;3]>,
}
impl Row {
    fn reset(&self) { self.cursor.set(0); self.count.set(0); self.events.set([Event{kind:0,value:0};3]); }
    fn record(&self, kind:u8, value:u64) {
        let index=self.count.get(); assert!(index<3,"callback trace overflow");
        let mut events=self.events.get(); events[index]=Event{kind,value};
        self.events.set(events); self.count.set(index+1);
    }
    fn trace(&self)->String {
        let mut values=Vec::new();
        for event in self.events.get().into_iter().take(self.count.get()) {
            let text=if event.kind==1 {
                if self.dynamic {format!("Row.value={}",event.value)} else {"Row.value".to_owned()}
            } else if self.dynamic { format!("Row.ready={}",event.value==1) } else {"Row.ready".to_owned()};
            values.push(format!("\"{}\"",text));
        }
        format!("[{}]",values.join(","))
    }
}
struct Binding;
impl generated::Host for Binding {
    type Row=Row;
    fn row_value<'call>(row:&'call Row)->u64 {
        let value=if row.dynamic {
            let cursor=row.cursor.get(); assert!(cursor<2,"unexpected repeated value callback");
            row.cursor.set(cursor+1); row.sequence[cursor]
        } else {row.value};
        row.record(1,value); value
    }
    fn row_ready<'call>(row:&'call Row)->bool {row.record(2,u64::from(row.ready)); row.ready}
}
#[derive(Clone,Copy)]
struct Case {value:u64,ready:bool,gate:u64,dynamic:bool,sequence:[u64;2]}
const CASES:&[Case]=&[
@CASES@
];
fn main() {
    let selected:usize=std::env::args().nth(1).expect("case index").parse().expect("numeric index");
    let case=CASES[selected];
    let row=Row {value:case.value,ready:case.ready,dynamic:case.dynamic,sequence:case.sequence,
        cursor:Cell::new(0),count:Cell::new(0),events:Cell::new([Event{kind:0,value:0};3])};
    row.reset();
    let safe=generated::evaluate::<Binding>(&row,case.gate);
    let safe_trace=row.trace();
    let unchanged_safe=row.value==case.value && row.ready==case.ready && row.sequence==case.sequence;
    row.reset();
    let (raw_ok,raw_word)=generated::observe_raw::<Binding>(&row,case.gate);
    let raw_trace=row.trace();
    let unchanged=unchanged_safe && row.value==case.value && row.ready==case.ready && row.sequence==case.sequence;
    let value=match safe {Some(v)=>v.to_string(),None=>"null".to_owned()};
    println!("{{\"safe\":{{\"ok\":{},\"value\":{}}},\"raw\":{{\"ok\":{},\"word\":{}}},\"safe_trace\":{},\"raw_trace\":{},\"unchanged_projected_input\":{}}}",
        safe.is_some(),value,raw_ok,raw_word,safe_trace,raw_trace,unchanged);
}
'''

COMPANION = r'''
// Observer-only companion: same public entry/host_api, no worker/ABI change.
#[inline(never)]
pub fn observe_raw<'call, H: Host>(x0: &'call H::Row, x1:u64)->(bool,u64) where H::Row:'call {
    let out=unsafe {entry(host_api::<H>(), x0 as *const _ as *const u8,x1)};
    (out.ok,out.f2)
}
'''


def main():
    global LAKE
    parser=argparse.ArgumentParser()
    parser.add_argument('--phase',choices=['baseline','candidate'],required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--attempt',default='')
    args=parser.parse_args()
    out=args.output.resolve()
    LAKE = args.lake.resolve(strict=True)
    require(out.is_relative_to(Path('/tmp')) and out != Path('/tmp'),
            'runtime outputs require an explicit dedicated /tmp directory')
    out.mkdir(parents=True,exist_ok=True)
    report_path=out/(args.phase+'-report.json')
    require(not report_path.exists(),'preserve prior phase report; choose explicit reviewed resume rather than overwriting')
    cases=json.loads((HERE/'CASES.json').read_text())
    adoption=json.loads((HERE/'ABI-ADOPTION.json').read_text())
    require(adoption['caller_output_pointer'] is False,'wrong adopted ABI')
    if args.phase=='candidate':
        require(json.loads((out/'baseline-report.json').read_text())['status']=='passed','baseline must pass before candidate')
    report={'schema':'host-fields-runtime/1','phase':args.phase,'attempt':args.attempt,'status':'running','freeze':FREEZE,
        'abi_adoption':adoption,'commands':[],'units':[],'observations':[],
        'counts':{'reference':0,'native_static_safe':0,'native_static_raw':0,'native_dynamic_safe':0,'native_dynamic_raw':0,'builds':0},
        'limits':['Original CASES physical_output forecasts retained; no output pointer at public by-value boundary; sentinel subgate inapplicable/unqualified.',
                  'Failure raw word0 is inactive ABI carrier, not Source payload. Safe/raw reset private callback state separately.',
                  'Cell callback events are not physical load counts; Reference compares static host values only.'],
        'owned_outputs':[]}
    owned=[]
    def save():
        temp=report_path.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(report_path)
    def command(label,argv,cwd=ROOT,timeout=120):
        started=time.monotonic()
        result=run_process(argv,cwd=cwd,timeout=timeout)
        row={'label':label,'argv':list(map(str,argv)),'cwd':str(cwd),'returncode':result.returncode,
             'stdout':result.stdout,'stderr':result.stderr,'elapsed':round(time.monotonic()-started,3)}
        report['commands'].append(row);save()
        require(result.returncode==0,'command failed: '+label+'\n'+result.stderr)
        return result.stdout
    def frozen(name):
        return command('freeze-'+name,['git','show',FREEZE+':surface/tests/host-fields/'+name])
    try:
        report['start_head']=command('start-head',['git','rev-parse','HEAD']).strip()
        report['tools']={}
        for name,argv in [('lean',[LAKE,'env','lean','--version']),('rustc',[shutil.which('rustc'),'-vV']),('clang',[shutil.which('clang'),'--version'])]:
            report['tools'][name]=command('version-'+name,argv,CORE if name=='lean' else ROOT)
        require(not os.environ.get('CARGO_TARGET_DIR'),'CARGO_TARGET_DIR unexpectedly set; no Cargo target is used here')
        providers=out/'frozen';providers.mkdir(exist_ok=True)
        for name in ['provider.vive','direct-core.vive','accessor.vive','candidate.vive']:
            text=frozen(name);path=providers/name
            if path.exists():equal(path.read_text(),text,'existing frozen file changed')
            else:path.write_text(text)
        provider=providers/'provider.vive'
        command('provider-admit',[CORE/'.lake/build/bin/vive','check',provider])
        snapshot=json.loads(command('provider-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',provider]))
        report['provider_snapshot']=snapshot
        interface=snapshot['interface']
        equal([n['name'] for n in interface['nominals']],['Row','Neighbor'],'provider nominal order differs')
        for nominal in interface['nominals']:
            require(nominal['hostView'] is True,'missing exact host authority')
            equal(nominal['fields'],[{'name':'value','ty':{'kind':'word'}},{'name':'ready','ty':{'kind':'bool'}}],'provider leaf schema differs')
        units=[]
        if args.phase=='baseline':
            for entry in ['run','repeated']:units.append({'kind':'direct-core','entry':entry,'style':'authored','procedure':'core_'+entry})
            source_kind='accessor'
        else:source_kind='candidate'
        for style in ['inline','shared']:
            for entry in ['run','repeated']:units.append({'kind':source_kind,'entry':entry,'style':style,'procedure':'surface_export'})
        for unit in units:
            identity='-'.join([unit['kind'],unit['style'],unit['entry']]);directory=out/(identity+('-'+args.attempt if args.attempt else ''))
            require(not directory.exists(),'preserve existing unit/failure: '+identity)
            directory.mkdir()
            if unit['kind']=='direct-core':source=providers/'direct-core.vive'
            else:
                source=directory/'generated.vive'
                options=['--core-library',provider,'--core-query','compiled','--lake',LAKE]
                source_file=providers/(unit['kind']+'.vive')
                command(identity+'-source-check',[sys.executable,ROOT/'surface/vive','check',source_file,*options])
                command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',source_file,'--entry',unit['entry'],*options])
                command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source_file,'--entry',unit['entry'],
                        '--calls',unit['style'],'--export-name','surface_export','--output',source,'--map',directory/'source-map.json',*options])
            command(identity+'-core-admit',[CORE/'.lake/build/bin/vive','check',source])
            unit['directory']=str(directory);unit['source']=str(source);report['units'].append(unit);save()
            static=[row for row in cases['behaviors'] if row['entry']==unit['entry']]
            dynamic=cases['native_only_effect_controls'] if unit['entry']=='repeated' else []
            tape=[]
            for row in static:
                tape.append({'id':row['id'],'procedure':unit['procedure'],'inputs':[
                    {'kind':'record','name':'Row','fields':[{'kind':'word','value':row['host']['value']},{'kind':'boolean','value':row['host']['ready']}]},
                    {'kind':'word','value':row['inputs'][0]}]})
            input_path=directory/'reference-inputs.json';input_path.write_text(json.dumps(tape,indent=2)+'\n')
            actual=json.loads(command(identity+'-reference',[LAKE,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,input_path],CORE))
            expected=[]
            for row in static:
                expected.append({'id':row['id'],'ok':row['expected']['status']=='returned','words':row['expected_reference']['outputs'],
                    'fault':None,'allocations':0,'owners_created':0,'owners_released':[],'elements_held':0,'byte_regions':[]})
            unit['reference']={'actual':actual,'expected':expected};save()
            equal(actual,expected,identity+' Reference differs from manual rows')
            report['counts']['reference']+=len(static)
            command(identity+'-bind-rust',[CORE/'.lake/build/bin/nativeC','bind-rust',source,directory,unit['procedure'],SYMBOL])
            original=(directory/(SYMBOL+'.rs')).read_text();native_c=directory/(SYMBOL+'.c')
            # Verify reviewed SAME-symbol marshaling before adding the observer companion.
            require('fn entry(api: *const HostApi, x0: *const u8, x1: u64) -> Output;' in original,'raw declaration changed')
            require('f2: u64,' in original,'raw output layout changed')
            require('let out = unsafe { entry(host_api::<H>(), x0 as *const _ as *const u8, x1) };' in original,'safe marshaling changed')
            tail='}\npub use self::binding::evaluate;'
            require(original.count(tail)==1,'cannot append companion at reviewed module boundary')
            observed=original.replace(tail,COMPANION+'}\npub use self::binding::{evaluate,observe_raw};')
            (directory/'generated-original.rs').write_text(original)
            (directory/'generated-observed.rs').write_text(observed)
            (directory/'observer-companion.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),observed.splitlines(True),fromfile='generated-original.rs',tofile='generated-observed.rs')))
            rows=static+dynamic
            literal=[]
            for row in rows:
                host=row['host'];sequence=host.get('value_sequence',[host.get('value',0)]*2)
                literal.append('Case{value:'+str(host.get('value',0))+'u64,ready:'+str(host['ready']).lower()+',gate:'+str(row['inputs'][0])+'u64,dynamic:'+str('value_sequence' in host).lower()+',sequence:['+','.join(str(n)+'u64' for n in sequence)+']},')
            observer=RUST.replace('@CASES@','\n'.join(literal));(directory/'observer.rs').write_text(observer)
            for mode,level in [('O0','0'),('O3','3')]:
                obj=directory/(mode+'.o');binary=directory/(mode+'.bin');owned.extend([obj,binary])
                report['owned_outputs'].extend(map(str,[obj,binary]));save()
                command(identity+'-'+mode+'-c-build',[shutil.which('clang'),'-std=c11','-O'+level,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',native_c,'-o',obj])
                command(identity+'-'+mode+'-rust-build',[shutil.which('rustc'),'--edition=2021','-C','opt-level='+level,'-Dwarnings',directory/'observer.rs','-C','link-arg='+str(obj),'-o',binary])
                report['counts']['builds']+=1
                for index,row in enumerate(rows):
                    observed_result=json.loads(command(identity+'-'+mode+'-'+row['id'],[binary,str(index)]))
                    ok=row['expected']['status']=='returned';value=row['expected']['value']
                    trace=row.get('expected_native_callback_trace',row.get('expected_callback_trace'))
                    expected_result={'safe':{'ok':ok,'value':value},'raw':{'ok':ok,'word':value if ok else 0},
                        'safe_trace':trace,'raw_trace':trace,'unchanged_projected_input':True}
                    cohort='static' if index<len(static) else 'dynamic'
                    report['observations'].append({'unit':identity,'mode':mode,'id':row['id'],'cohort':cohort,'actual':observed_result,'expected':expected_result,
                        'inactive_raw_failure_word':not ok,'sentinel_gate':'inapplicable/unqualified at by-value ABI'})
                    save();equal(observed_result,expected_result,identity+' '+mode+' '+row['id']+' native differs')
                    report['counts']['native_'+cohort+'_safe']+=1;report['counts']['native_'+cohort+'_raw']+=1
                save()
            print('passed '+identity,flush=True)
        report['end_head']=command('end-head',['git','rev-parse','HEAD']).strip()
        report['status']='passed'
    except BaseException as error:
        report['status']='failed';report['error']=str(error);save();raise
    finally:
        # Sequential owned processes have finished; retire only this run's compiled outputs.
        active=run_process(['ps','-eo','pid,args'],timeout=10).stdout
        competing=[line for line in active.splitlines() if any(str(p) in line for p in owned) and ('rustc ' in line or 'clang ' in line)]
        report['cleanup']={'owned_compiler_processes':competing,'removed':[],'bytes_recovered':0}
        if not competing:
            for path in owned:
                if path.is_file():
                    size=path.stat().st_size;report['cleanup']['bytes_recovered']+=size
                    report['cleanup']['removed'].append({'path':str(path),'bytes':size});path.unlink()
        save()
    print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup_bytes':report['cleanup']['bytes_recovered'],'report':str(report_path)}),flush=True)


if __name__=='__main__':
    main()
