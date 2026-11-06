#!/usr/bin/env python3
"""Qualify frozen Core host entries through independently shaped Rust callers.

This receiver admits no Surface host syntax. GlobalAlloc instrumentation is a
trusted observer of method attempts, not a universal no-copy or purity proof.
"""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT/'core'
PLAN_FREEZE = 'ae16630a2'
BEHAVIOR_FREEZE = '4dcb3af2d'
PROVIDER_FREEZE = '794c15428'
SOURCE_FREEZE = '5fb515177'
sys.path.insert(0,str(ROOT))
from surface.tests.cross_layer.processes import run_process
evidence = import_module('surface.tests.host-ordering.evidence')


from surface.tests.cross_layer.native_commands import interface_command

def require(condition,message):
    if not condition:
        raise RuntimeError(message)


def same(actual,expected,message):
    require(json.dumps(actual,sort_keys=True) == json.dumps(expected,sort_keys=True),message)


def decode(text):
    def fields(pairs):
        result = {}
        for key,value in pairs:
            require(key not in result,'duplicate JSON field '+key)
            result[key] = value
        return result
    return json.loads(text,object_pairs_hook=fields)


def unique(rows,key,label):
    result = {}
    for row in rows:
        identity = key(row)
        require(identity not in result,'duplicate '+label+': '+str(identity))
        result[identity] = row
    return result


HOST_SCHEMA = [
    dict(name='Order',fields=[dict(name='conditions',ty=dict(kind='host-slice',element=dict(kind='host-record',name='Condition')))]),
    dict(name='Condition',fields=[dict(name='fields',ty=dict(kind='host-slice',element=dict(kind='str'))),
                                  dict(name='desc',ty=dict(kind='bool'))]),
    dict(name='Index',fields=[dict(name='fields',ty=dict(kind='host-slice',element=dict(kind='host-record',name='IndexField')))]),
    dict(name='IndexField',fields=[dict(name='name',ty=dict(kind='str')),dict(name='desc',ty=dict(kind='bool'))]),
]
PROCEDURES = ['first_desc7','first_desc0','success_wide','error_wide','success_max','error_max']


def build_units(plan,behavior,controls):
    """Select input rows and frozen carrier facts, without running a decision oracle."""
    same(plan['format'],'host-ordering-native-plan-1','wrong native plan')
    same(plan['freezes'],dict(behavior=BEHAVIOR_FREEZE,providers=PROVIDER_FREEZE),'wrong behavior freezes')
    same(plan['coverage'],dict(exports=13,builds=26,native_observations=120),'changed native scope')
    same(plan['profiles'],[dict(name='O0',rustc_flags=['-C','opt-level=0']),
                           dict(name='O3',rustc_flags=['-C','opt-level=3'])],'changed native profiles')
    require(len(behavior['cases']) == 36 and len(controls['cases']) == 12,'changed frozen input counts')
    unique(behavior['cases'],lambda r:r['id'],'ordering input')
    unique(controls['cases'],lambda r:r['id'],'provider input')
    same([p['name'] for p in controls['procedures']],PROCEDURES,'changed provider names')
    groups = unique(plan['units'],lambda r:r['id'],'native group')
    same(sorted(groups),['capture-controls','direct-controls','ordering'],'changed native groups')
    expected_groups = {
        'ordering':dict(source='core/bench/defradb-ordering/host.vive',input_records=['Order','Index'],
                        host_schema=['Order','Condition','Index','IndexField'],result_carrier='(bool,u64)',cases=36),
        'direct-controls':dict(source='surface/tests/host-ordering/provider.vive',input_records=['Order'],
                               host_schema=['Order','Condition'],result_carrier='(bool,u64)',cases=12),
        'capture-controls':dict(source='surface/tests/host-ordering/capture.vive',input_records=['Order'],
                                host_schema=['Order','Condition'],result_carrier='Option<(u64,u64)>',cases=12),
    }
    result = []
    for group in plan['units']:
        wanted = expected_groups[group['id']]
        same({k:group[k] for k in wanted},wanted,'changed authored host ABI group')
        if group['id'] == 'ordering':
            same(group['entry'],'ordering_host','changed ordering root')
            entries = [group['entry']]
        else:
            entries = [('capture_' if group['id'] == 'capture-controls' else '')+p for p in PROCEDURES]
            same(group['entries'],entries,'changed provider roots')
        count = 0
        for entry in entries:
            capture = group['id'] == 'capture-controls'
            procedure = entry.removeprefix('capture_') if capture else entry
            rows = behavior['cases'] if group['id'] == 'ordering' else [r for r in controls['cases'] if r['procedure'] == procedure]
            require(bool(rows),'entry has no frozen native input')
            result.append(dict(id=entry,group=group['id'],source=group['source'],entry=entry,
                input_records=group['input_records'],host_schema=group['host_schema'],result_carrier=group['result_carrier'],
                capture=capture,ordering=group['id'] == 'ordering',rows=rows))
            count += len(rows)
        same(count,group['cases'],'group row count differs')
    require(len(result) == 13 and sum(len(unit['rows']) for unit in result) == 60,'changed native unit coverage')
    unique(result,lambda unit:unit['id'],'native unit')
    return result


def expected_native(unit,row):
    """Project earlier literals; a direct native false still carries its word."""
    if unit['ordering']:
        require(row['expected']['ok'] is True and type(row['expected']['code']) is int and
                row['expected']['code'] in (0,1,2),'invalid ordering literal')
        answer = dict(ok=row['expected']['ok'],words=[row['expected']['code']])
    elif unit['capture']:
        answer = {k:row['checked_capture'][k] for k in ('ok','words')}
        require(answer['ok'] is True and len(answer['words']) == 2,'invalid capture literal')
    else:
        require(type(row['internal']['ok']) is bool,'invalid direct ordinary outcome')
        answer = dict(ok=row['internal']['ok'],words=[row['internal']['value']])
    require(all(type(v) is int and 0 <= v < 2**64 for v in answer['words']),'invalid unsigned result literal')
    return dict(**answer,allocations=dict(alloc=0,alloc_zeroed=0,realloc=0,dealloc=0),unchanged_input=True)


def check_declaration(interface,unit):
    procedures = unique(interface['procedures'],lambda p:p['name'],'checked procedure')
    require(unit['entry'] in procedures,'missing checked native entry')
    procedure = procedures[unit['entry']]
    require(all(not procedure[k] for k in ('params','keyParams','orderParams')),'unexpected generic native root')
    expected = [dict(ty=dict(kind='host-record',name=name),entry=True,ok=True,err=True)
                for name in unit['input_records']]
    expected += [dict(ty=dict(kind='word'),entry=False,ok=True,err=not unit['capture'])]*(2 if unit['capture'] else 1)
    same([formal['name'] for formal in procedure['formals']],
         [name.lower() for name in unit['input_records']]+(['tag','value'] if unit['capture'] else ['result']),
         'authored host formal/result order changed')
    same([{k:f[k] for k in ('ty','entry','ok','err')} for f in procedure['formals']],expected,
         'native root kinds/arity/exit masks differ from authored ABI')
    for index,formal in enumerate(procedure['formals']):
        require(all(formal.get(k) is None for k in ('loanFrom','loanFromAny','pairedFrom')),'unexpected returned loan')
        if index < len(unit['input_records']):
            require(formal.get('valueInput') is True,'host root lost retained value-input contract')
    nominals = unique(interface['nominals'],lambda n:n['name'],'host schema record')
    for schema in HOST_SCHEMA:
        require(schema['name'] in nominals,'missing checked schema record')
        actual = nominals[schema['name']]
        same(actual['fields'],schema['fields'],'host field order/type changed')
        same({k:actual[k] for k in ('params','resource','hostOwned','anchor','constructible')},
             dict(params=[],resource=False,hostOwned=False,anchor=None,constructible=True),'host schema contract changed')
        require(all(actual.get(k) is None for k in ('pairedRoots','pairedFields','anchorField')),'unexpected schema dependency')
    # Bind the authored Rust trait closure independently of generated Rust text.
    pending,used = list(unit['input_records']),set()
    while pending:
        name = pending.pop()
        if name in used:
            continue
        require(name in nominals,'missing transitive host record')
        used.add(name)
        for field in nominals[name]['fields']:
            ty = field['ty']
            if ty.get('kind') == 'host-slice':
                ty = ty['element']
            if ty.get('kind') == 'host-record':
                pending.append(ty['name'])
    same([s['name'] for s in HOST_SCHEMA if s['name'] in used],unit['host_schema'],'wrong authored host trait closure')
    return procedure


def rust_text(value):
    require(type(value) is str,'host text input must be a string')
    encoded = value.encode('utf-8')
    return 'String::from_utf8(vec!['+','.join(str(byte) for byte in encoded)+']).expect("frozen UTF-8 input")'


def rust_order(order):
    require(set(order) == {'conditions'} and type(order['conditions']) is list,'invalid Order shape')
    conditions = []
    for condition in order['conditions']:
        require(set(condition) == {'fields','desc'} and type(condition['fields']) is list and
                type(condition['desc']) is bool,'invalid Condition shape')
        conditions.append('Condition { fields: vec!['+','.join(map(rust_text,condition['fields']))+'], desc: '+
                          str(condition['desc']).lower()+' }')
    return 'Order { conditions: vec!['+','.join(conditions)+'] }'


def rust_index(index):
    require(set(index) == {'fields'} and type(index['fields']) is list,'invalid Index shape')
    fields = []
    for field in index['fields']:
        require(set(field) == {'name','desc'} and type(field['desc']) is bool,'invalid IndexField shape')
        fields.append('IndexField { name: '+rust_text(field['name'])+', desc: '+str(field['desc']).lower()+' }')
    return 'Index { fields: vec!['+','.join(fields)+'] }'


RUST_OBSERVER = r'''#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]
#[cfg(not(target_pointer_width="64"))]
compile_error!("observer requires a 64-bit Rust target");
use std::alloc::{GlobalAlloc,Layout,System};
use std::sync::atomic::{AtomicBool,AtomicUsize,Ordering};
mod generated { include!("generated.rs"); }

#[derive(Clone,Debug,PartialEq,Eq)]
struct Order { conditions: Vec<Condition> }
#[derive(Clone,Debug,PartialEq,Eq)]
struct Condition { fields: Vec<String>, desc: bool }
#[derive(Clone,Debug,PartialEq,Eq)]
struct Index { fields: Vec<IndexField> }
#[derive(Clone,Debug,PartialEq,Eq)]
struct IndexField { name: String, desc: bool }
struct Binding;
impl generated::Host for Binding {
    type Order = Order;
    type Condition = Condition;
    fn order_conditions<'call>(x: &'call Self::Order) -> &'call [Self::Condition] { &x.conditions }
    fn condition_fields<'call>(x: &'call Self::Condition) -> &'call [String] { &x.fields }
    fn condition_desc<'call>(x: &'call Self::Condition) -> bool { x.desc }
@INDEX_BINDING@
}

struct CountingAllocator;
#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;
static WATCHING: AtomicBool = AtomicBool::new(false);
static ALLOC: AtomicUsize = AtomicUsize::new(0);
static ZEROED: AtomicUsize = AtomicUsize::new(0);
static REALLOC: AtomicUsize = AtomicUsize::new(0);
static DEALLOC: AtomicUsize = AtomicUsize::new(0);
fn count(counter: &AtomicUsize) {
    if WATCHING.load(Ordering::Relaxed) { counter.fetch_add(1,Ordering::Relaxed); }
}
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self,layout: Layout) -> *mut u8 {
        count(&ALLOC); unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self,layout: Layout) -> *mut u8 {
        count(&ZEROED); unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self,ptr: *mut u8,layout: Layout,size: usize) -> *mut u8 {
        count(&REALLOC); unsafe { System.realloc(ptr,layout,size) }
    }
    unsafe fn dealloc(&self,ptr: *mut u8,layout: Layout) {
        count(&DEALLOC); unsafe { System.dealloc(ptr,layout) }
    }
}
#[derive(Clone,Copy)]
struct Counts { alloc: usize, zeroed: usize, realloc: usize, dealloc: usize }
fn measure<T>(body: impl FnOnce() -> T) -> (T,Counts) {
    for counter in [&ALLOC,&ZEROED,&REALLOC,&DEALLOC] { counter.store(0,Ordering::Relaxed); }
    WATCHING.store(true,Ordering::SeqCst);
    let result = body();
    WATCHING.store(false,Ordering::SeqCst);
    let counts = Counts { alloc: ALLOC.load(Ordering::Relaxed), zeroed: ZEROED.load(Ordering::Relaxed),
        realloc: REALLOC.load(Ordering::Relaxed), dealloc: DEALLOC.load(Ordering::Relaxed) };
    (result,counts)
}
fn publish(ok: bool,first: Option<u64>,second: Option<u64>,counts: Counts,unchanged: bool) {
    print!("{{\"ok\":{},\"words\":[",ok);
    if let Some(value) = first { print!("{}",value); }
    if let Some(value) = second { print!(",{}",value); }
    println!("],\"allocations\":{{\"alloc\":{},\"alloc_zeroed\":{},\"realloc\":{},\"dealloc\":{}}},\"unchanged_input\":{}}}",
        counts.alloc,counts.zeroed,counts.realloc,counts.dealloc,unchanged);
}
fn input(selected: usize) -> @INPUT_TYPE@ {
    match selected {
@INPUT_ROWS@
        _ => panic!("input row outside frozen observer"),
    }
}
fn checked_evaluate<'call>(@PARAMETER_DECLARATIONS@) -> @CARRIER@ {
    // The renderer's associated-type outlives bounds make its lifetime early
    // bound. Check its exact signature at this chosen borrow lifetime.
    let evaluate: fn(@ARGUMENT_TYPES@) -> @CARRIER@ = generated::evaluate::<Binding>;
    evaluate(@PARAMETER_NAMES@)
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len()!=2 { std::process::exit(2); }
    let selected: usize = match args[1].parse() { Ok(value) => value, Err(_) => std::process::exit(2) };
    if selected>=@ROW_COUNT@ { std::process::exit(2); }
    // Input construction and exact snapshots precede the measured call.
@SETUP@
    let (result,counts) = measure(|| checked_evaluate(@ARGUMENTS@));
    let unchanged = @UNCHANGED@;
@PUBLISH@
}
'''


def render_observer(unit,rows):
    """Render only inputs and an authored signature; no expected result literals."""
    require(bool(rows),'native observer needs an input')
    ordering = unit['input_records'] == ['Order','Index']
    require(ordering or unit['input_records'] == ['Order'],'unsupported native input roots')
    same(unit['result_carrier'],'Option<(u64,u64)>' if unit['capture'] else '(bool,u64)','unsupported native carrier')
    inputs = []
    for index,row in enumerate(rows):
        value = rust_order(row['order'])
        if ordering:
            value = '('+value+','+rust_index(row['index'])+')'
        inputs.append('        '+str(index)+' => '+value+',')
    replacements = dict(INPUT_ROWS='\n'.join(inputs),ROW_COUNT=str(len(rows)),CARRIER=unit['result_carrier'])
    if ordering:
        replacements.update(INPUT_TYPE='(Order,Index)',ARGUMENT_TYPES="&'call Order,&'call Index",
            PARAMETER_DECLARATIONS="order: &'call Order,index: &'call Index",PARAMETER_NAMES='order,index',
            SETUP='    let (order,index) = input(selected);\n    let before_order = order.clone();\n    let before_index = index.clone();',
            ARGUMENTS='std::hint::black_box(&order),std::hint::black_box(&index)',
            UNCHANGED='order==before_order && index==before_index',INDEX_BINDING='''    type Index = Index;
    type IndexField = IndexField;
    fn index_fields<'call>(x: &'call Self::Index) -> &'call [Self::IndexField] { &x.fields }
    fn indexfield_name<'call>(x: &'call Self::IndexField) -> &'call str { &x.name }
    fn indexfield_desc<'call>(x: &'call Self::IndexField) -> bool { x.desc }''')
    else:
        replacements.update(INPUT_TYPE='Order',ARGUMENT_TYPES="&'call Order",INDEX_BINDING='',
            PARAMETER_DECLARATIONS="order: &'call Order",PARAMETER_NAMES='order',
            SETUP='    let order = input(selected);\n    let before_order = order.clone();',
            ARGUMENTS='std::hint::black_box(&order)',UNCHANGED='order==before_order')
    replacements['PUBLISH'] = '''    match result {
        Some((tag,value)) => publish(true,Some(tag),Some(value),counts,unchanged),
        None => publish(false,None,None,counts,unchanged),
    }''' if unit['capture'] else '    let (ok,value) = result;\n    publish(ok,Some(value),None,counts,unchanged);'
    text = RUST_OBSERVER
    for key,value in replacements.items():
        text = text.replace('@'+key+'@',value)
    require('@' not in text,'unexpanded Rust observer template')
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--core-controls',type=Path,required=True,
                        help='passing Core-only report.json beside its retained input tapes')
    parser.add_argument('--rustc',default='rustc')
    parser.add_argument('--artifacts',type=Path,required=True)
    args = parser.parse_args()
    out,lake,controls_path = args.artifacts.resolve(),args.lake.resolve(),args.core_controls.resolve()
    require(out.is_relative_to(ROOT/'.local') and out != ROOT/'.local',
            'native artifacts must use an isolated ignored .local directory')
    out.mkdir(parents=True,exist_ok=False)
    controls_root = controls_path.parent
    report = dict(native_backend="c", status='running',commands=[],snapshots=[],artifacts=[],observations=[],core_admissions=0,
        declaration_snapshots=0,exports=0,builds=0,native_observations=0,source_execution=False,
        reference_execution=False,native_execution=False,
        limits='Finite Core-to-safe-Rust host observations with trusted allocator instrumentation. '
               'No Surface host admission,Source-authored ordering,lifetime/purity/Sorted proof,no-copy theorem or performance claim.',
        artifact_retention='Owned Rust executables and generated source retained for parent qualification and cleanup;no Cargo cache created.')

    def git(*argv):
        return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()

    def norm(value):
        return str(value).replace(str(out),'$RUN_ROOT').replace(str(controls_root),'$CORE_RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report,indent=2))+'\n'); path.replace(out/'report.json')

    dependencies = ['core','surface/tests/cross_layer/processes.py',str(HERE.relative_to(ROOT))]

    def unchanged():
        require(git('rev-parse','HEAD') == report['source_revision'],'HEAD changed during native host qualification')
        require(not git('status','--porcelain','--',*dependencies),'guarded native host dependency dirty')

    def run(label,argv,cwd=ROOT):
        argv = interface_command(argv, native=True, root=ROOT)
        try:
            result = run_process(argv,cwd=cwd,timeout=180)
        except BaseException as error:
            report['commands'].append(dict(label=label,argv=list(map(norm,argv)),outcome=type(error).__name__,
                stdout=norm(getattr(error,'stdout','') or ''),stderr=norm(getattr(error,'stderr','') or '')))
            save(); raise
        report['commands'].append(dict(label=label,argv=list(map(norm,argv)),returncode=result.returncode,
                                       stdout=norm(result.stdout),stderr=norm(result.stderr))); save()
        require(result.returncode == 0 and not result.stderr,label+': '+str(result.returncode)+' '+result.stderr[-2400:])
        return result.stdout

    save()
    try:
        report.update(source_revision=git('rev-parse','HEAD'),core_tools_built_from=git('rev-parse',args.core_tools_built_from))
        unchanged(); require(not git('diff',report['core_tools_built_from'],report['source_revision'],'--','core'),
                             'Core differs from recorded native binding tool build')
        require(bool(git('check-ignore',str(out.relative_to(ROOT)))),'native artifact directory is not ignored')
        report['freezes'] = []
        for freeze,names in [(PLAN_FREEZE,['native-plan.json']),(BEHAVIOR_FREEZE,['behavior.json']),
                              (PROVIDER_FREEZE,['provider-cases.json']),(SOURCE_FREEZE,['provider.vive','capture.vive'])]:
            revision = git('rev-parse',freeze)
            for name in names:
                path = HERE/name; relative = path.relative_to(ROOT).as_posix()
                require(subprocess.check_output(['git','show',revision+':'+relative],cwd=ROOT) == path.read_bytes(),
                        'changed frozen native host input '+name)
                report['freezes'].append(dict(path=relative,revision=revision))
        plan,behavior,controls = [decode((HERE/name).read_text()) for name in ('native-plan.json','behavior.json','provider-cases.json')]
        units = build_units(plan,behavior,controls)
        report['plan'],report['behavior'],report['provider_controls'] = plan,behavior,controls
        prior = decode(controls_path.read_text())
        report['core_validation'] = evidence.validate(prior)
        report['core_controls'] = decode(json.dumps(prior).replace('$RUN_ROOT','$CORE_RUN_ROOT'))
        executed = ['core','surface/tests/host-ordering/check_core.py','surface/tests/host-ordering/HostReference.lean',
                    'surface/tests/host-ordering/provider.vive','surface/tests/host-ordering/capture.vive',
                    'surface/tests/cross_layer/processes.py']
        require(not git('diff',prior['source_revision'],report['source_revision'],'--',*executed),
                'Core-only receipt dependencies differ from native qualification')
        require(not git('diff',prior['core_tools_built_from'],report['source_revision'],'--','core'),
                'Core-only tool build differs from current Core')
        core_sources = {'ordering':CORE/'bench/defradb-ordering/host.vive',
                        'provider':HERE/'provider.vive','capture':HERE/'capture.vive'}
        old_commands = unique(prior['commands'],lambda row:row['label'],'Core prerequisite command')
        old_lake = old_commands['lean-version']['argv'][0]
        same(old_commands['lean-version']['argv'],[old_lake,'env','lean','--version'],'wrong prior Lean command')
        subjects = unique(prior['subjects'],lambda row:row['name'],'Core prerequisite subject')
        for name,source in core_sources.items():
            source_name = str(source).replace(str(ROOT),'$VIVE_ROOT')
            same(old_commands[name+'-admit']['argv'],['$VIVE_ROOT/core/.lake/build/bin/vive','check',source_name],
                 'wrong prior Core admission path')
            same(old_commands[name+'-declarations']['argv'],['$VIVE_ROOT/core/.lake/build/bin/declarations',source_name],
                 'wrong prior checked declaration path')
            same(old_commands[name+'-reference']['argv'],[old_lake,'env','lean','--run',
                '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean',source_name,'$RUN_ROOT/'+name+'-inputs.json'],
                'wrong prior host/reference input paths')
            same(decode((controls_root/(name+'-inputs.json')).read_text()),subjects[name]['inputs'],
                 'retained Core-only input tape differs from frozen validated rows')
        save()
        executable = shutil.which(args.rustc)
        require(executable is not None,'rustc is unavailable')
        rustc = Path(executable).absolute()  # Preserve a rustup shim's basename.
        verbose = run('rustc-version',[rustc,'-vV'])
        fields = {}
        for line in verbose.splitlines():
            if ': ' in line:
                key,value = line.split(': ',1)
                require(key not in fields,'duplicate rustc version field'); fields[key] = value
        target = fields.get('host')
        require(type(target) is str and re.fullmatch(r'[A-Za-z0-9_.-]+',target),'missing actual Rust target')
        cfg = run('rustc-target-cfg',[rustc,'--print','cfg','--target',target]).splitlines()
        require('target_pointer_width="64"' in cfg,'native host qualification requires the actual 64-bit Rust target')
        report['rustc'] = dict(path=str(rustc),verbose=verbose,target=target,cfg=cfg)
        run('lean-version',[lake,'env','lean','--version'],cwd=CORE)
        snapshots = {}
        for group in plan['units']:
            source = (ROOT/group['source']).resolve()
            require(run(group['id']+'-admit',[CORE/'.lake/build/bin/vive','check',source]).startswith('checked '),
                    'missing actual Core admission'); report['core_admissions'] += 1
            snapshot = decode(run(group['id']+'-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',source]))
            require(type(snapshot['version']) is int and snapshot['version'] == 1 and
                    Path(snapshot['entry']).resolve() == source,'wrong checked snapshot root')
            inputs = snapshot['sources']
            require(all(type(row) is list and len(row) == 2 and all(type(x) is str for x in row) for row in inputs),
                    'malformed checked source snapshot')
            texts = unique(inputs,lambda row:str(Path(row[0]).resolve()),'checked source path')
            expected_paths = {str((CORE/'bench/defradb-ordering/host.vive').resolve())}
            if group['id'] != 'ordering':
                expected_paths.add(str((HERE/'provider.vive').resolve()))
            if group['id'] == 'capture-controls':
                expected_paths.add(str((HERE/'capture.vive').resolve()))
            same(sorted(texts),sorted(expected_paths),'unexpected checked source closure')
            for path,pair in texts.items():
                same(Path(path).read_text(),pair[1],'checked source differs from actual guarded input')
            for unit in units:
                if unit['group'] == group['id']:
                    check_declaration(snapshot['interface'],unit)
            snapshots[group['id']] = snapshot
            report['snapshots'].append(dict(group=group['id'],snapshot=snapshot))
            report['declaration_snapshots'] += 1
            unchanged(); save()
        for unit in units:
            directory = out/unit['id']; directory.mkdir()
            source = ROOT/unit['source']
            generated = run(unit['id']+'-export',[CORE/'tools/rust_host.py','export',source,unit['entry']],cwd=CORE)
            require(bool(generated.strip()),'the Rust binding is empty')
            (directory/'generated.rs').write_text(generated); report['exports'] += 1
            observer = render_observer(unit,unit['rows']); path = directory/'observer.rs'; path.write_text(observer)
            report['artifacts'].append(dict(unit=unit['id'],entry=unit['entry'],source=unit['source'],
                input_records=unit['input_records'],host_schema=unit['host_schema'],carrier=unit['result_carrier'],
                inputs=[{key:row[key] for key in ('order','index') if key in row} for row in unit['rows']],
                generated=generated,observer=observer))
            for profile in plan['profiles']:
                binary = directory/(profile['name']+'.bin')
                run(unit['id']+'-'+profile['name']+'-build',[rustc,'--edition=2021','--target',target,
                    *profile['rustc_flags'],'-Dwarnings',path,'-o',binary]); report['builds'] += 1
                for index,row in enumerate(unit['rows']):
                    report['native_execution'] = True
                    actual = decode(run(unit['id']+'-'+profile['name']+'-'+row['id'],[binary,index]))
                    expected = expected_native(unit,row)
                    same(actual,expected,'native carrier/allocation/input observation differs: '+unit['id']+'/'+row['id'])
                    report['observations'].append(dict(unit=unit['id'],mode=profile['name'],case=row['id'],
                        inputs={key:row[key] for key in ('order','index') if key in row},actual=actual,expected=expected))
                    report['native_observations'] += 1
                unchanged(); save()
        same([report[key] for key in ('core_admissions','declaration_snapshots','exports','builds','native_observations')],
             [3,3,13,26,120],'native qualification coverage differs')
        unique(report['artifacts'],lambda artifact:artifact['unit'],'native artifact')
        unique(report['observations'],lambda row:(row['unit'],row['mode'],row['case']),'native observation')
        unique(report['commands'],lambda row:row['label'],'native command')
        unchanged(); report['status'] = 'passed-Core-native-bindings-host-controls-only'; save()
        print('PASS:13 native Rust bindings/26 sequential Rust builds/120 host observations;no Surface execution')
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error)); save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            raise
        print('FAIL:',error,file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
