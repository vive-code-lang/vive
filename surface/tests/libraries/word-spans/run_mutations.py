#!/usr/bin/env python3
"""Require admitted word-span counterexamples with frozen changed predictions.

The prerequisite validator checks finite receipts, not execution attestation.
Compile errors, crashes and missing work never count as semantic detections.
"""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
PLAN_FREEZE = '30c450b39'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.fault_diagnostics import FaultDiagnostic
from surface.tests.cross_layer.processes import run_process
runtime = import_module('surface.tests.libraries.word-spans.run_runtime')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def unique(rows, key, label):
    result = {}
    for row in rows:
        value = key(row)
        require(value not in result, 'duplicate '+label+': '+str(value))
        result[value] = row
    return result


def decode(text):
    def fields(pairs):
        result = {}
        for key,value in pairs:
            require(key not in result, 'duplicate JSON field '+key)
            result[key] = value
        return result
    return json.loads(text,object_pairs_hook=fields)


def campaigns(contract, metadata, effects, behavior):
    """Join only authored Source contracts and literal oracles."""
    shapes = unique(metadata['programs'], lambda r: r['id'], 'shape')
    values = unique(behavior['cases'], lambda r: r['id'], 'behavior')
    result = []
    for case in contract['cases']:
        if case['candidate']['status'] != 'checked':
            continue
        rows = []
        for identity in case['observation_ids']:
            original = values[identity]
            row = {k: original[k] for k in ('id', 'backing', 'begin', 'end', 'inputs', 'source')}
            if row['source']['outcome'] == 'fault':
                row['fault_anchor'] = original['core']['fault']
            rows.append(row)
        rows += case.get('literal_observations', [])
        same(bool(rows), shapes[case['id']]['runtime_rows'], 'changed runtime selection')
        if rows:
            result.append(dict(id=case['id'], files=case['files'], provider=case['provider'],
                               shape=shapes[case['id']], rows=rows, effects=False))
    for case in effects['cases']:
        rows = [dict(id=r['id'], backing=r['backing'], begin=0, end=len(r['backing']), inputs=r['inputs'],
                     source=dict(outcome=r['outcome'], payload=r['payload']), trace=r['trace'])
                for r in case['observations']]
        result.append(dict(id='effects-'+case['id'], files={'source.vive':case['source']}, provider=True,
                           shape=shapes['effects-'+case['id']], rows=rows, effects=True))
    require(len(result) == 22 and sum(len(c['rows']) for c in result) == 80, 'changed runtime corpus')
    unique(result, lambda c: c['id'], 'campaign')
    for case in result:
        unique(case['rows'], lambda r: r['id'], 'history')
    return result


def reference_expected(row, shape, provider=None, sites=(), effects=None, diagnostic=FaultDiagnostic.AUTHORED):
    if row['source']['outcome'] == 'fault':
        anchor = runtime.fault_site(effects['reference_provider'], 'probe') if effects else row['fault_anchor']
        text = effects['reference_provider'] if effects else (HERE/'provider.vive').read_text()
        same(anchor, runtime.fault_site(text, anchor['procedure']), 'Fault source anchor changed')
        row = {**row,'fault_anchor':anchor}
    return runtime.expected_reference(row, shape, provider, sites, diagnostic)


def validate_runtime(data, selected=None, metadata=None, effects=None):
    """Validate complete runtime command/artifact coverage against frozen inputs.

    Optional explicit fixtures support independent corruption tests. This pure
    receipt check does not load tools or treat a claimed count as executed work.
    The caller separately checks Git dependencies and retained on-disk products.
    """
    diagnostic = FaultDiagnostic.recorded(data)
    metadata = runtime.load('runtime-shapes.json') if metadata is None else metadata
    effects = runtime.load_effects() if effects is None else effects
    selected = campaigns(runtime.load('source-cases.json'), metadata, effects,
                         runtime.load('behavior.json')) if selected is None else selected
    require(data['status'] == 'passed-bounded-source-runtime', 'runtime prerequisite did not pass')
    require(all(type(data[k]) is int for k in ('core_admissions','provider_admissions','authority_refusals',
                'reference_observations','native_observations')), 'runtime counters must be integers')
    same([data[k] for k in ('core_admissions','provider_admissions','authority_refusals',
                           'reference_observations','native_observations')], [48,3,8,160,954], 'runtime counts differ')
    same(data['effect_provider_correction'], runtime.load('effect-corrections.json'), 'effect correction differs')
    for field in ('source_revision','core_tools_built_from','candidate_source','source_freeze','shape_freeze'):
        require(re.fullmatch('[0-9a-f]{40}', data[field]) is not None, 'invalid runtime revision '+field)
    require(data['source_freeze'].startswith(runtime.SOURCE_FREEZE) and
            data['shape_freeze'].startswith(runtime.SHAPE_FREEZE), 'wrong prerequisite freezes')
    for row in data['commands']:
        require(type(row.get('argv')) is list and all(type(x) is str for x in row['argv']) and
                type(row.get('stdout')) is str and type(row.get('stderr')) is str,
                'missing or malformed runtime command arguments/logs')
    commands = unique(data['commands'], lambda r:r['label'], 'runtime command')
    artifacts = unique(data['artifacts'], lambda r:(r['subject'],r['receiver']), 'runtime artifact')
    references = unique(data['reference'], lambda r:r['subject'], 'Reference subject')
    native = unique(data['native'], lambda r:(r['subject'],r['mode'],r['placement'],r['case']), 'native observation')
    programs = unique(data['programs'], lambda r:r['id'], 'runtime program')
    same(sorted(programs), sorted(c['id'] for c in selected), 'missing/extra runtime programs')
    require('lean-version' in commands, 'missing Lean version command')
    lean = commands['lean-version']['argv'][0]
    require(bool(lean), 'empty Lean tool path')
    first_api = next((r for label,r in commands.items() if label.endswith('-reference-api')), None)
    require(first_api is not None and bool(first_api['argv']), 'missing Source API commands')
    python = first_api['argv'][0]
    expected_commands, expected_artifacts, expected_references, expected_native = {}, set(), set(), set()

    def command(label, argv, code=0):
        require(label not in expected_commands, 'duplicate authored command obligation')
        expected_commands[label] = (argv,code)
        require(label in commands, 'missing runtime command '+label)
        item = commands[label]
        require('outcome' not in item and type(item['returncode']) is int, 'unfinished runtime command '+label)
        same(item['argv'], list(map(str,argv)), 'changed runtime command arguments '+label)
        same(item['returncode'], code, 'wrong runtime command exit '+label)
        require(not item['stderr'] if code == 0 else not item['stdout'], 'wrong runtime command stream '+label)
        if code:
            require('requires host trust' in item['stderr'], 'wrong foreign-authority refusal')
        return item['stdout']

    command('clang-version',['clang-18','--version'])
    command('lean-version',[lean,'env','lean','--version'])
    for kind in ('ordinary','reference','native'):
        path = '$VIVE_ROOT/surface/tests/libraries/word-spans/provider.vive' if kind == 'ordinary' else '$RUN_ROOT/'+kind+'-provider.vive'
        require(command(kind+'-provider-admit',['$VIVE_ROOT/core/.lake/build/bin/vive','check',path]).startswith('checked '),
                'missing provider admission receipt')
    for case in selected:
        shape, rows = case['shape'], case['rows']
        same(programs[case['id']], dict(id=case['id'],shape=shape,histories=len(rows),effects=case['effects']),
             'runtime program contract changed')
        span = shape['input_kinds'][:1] == ['span']
        for strategy in ('inline','shared'):
            subject = case['id']+'-'+strategy
            folder = '$RUN_ROOT/'+case['id']+'/'+strategy
            source = '$RUN_ROOT/'+case['id']+'/source.vive'
            for receiver in (('reference','native') if case['effects'] else ('reference',)):
                key = (subject,receiver); expected_artifacts.add(key)
                require(key in artifacts, 'missing emitted Core artifact')
                artifact = artifacts[key]
                core, mapping = folder+'/'+receiver+'.vive', folder+'/'+receiver+'.map.json'
                provider = ('$RUN_ROOT/'+receiver+'-provider.vive' if case['effects'] else
                            '$VIVE_ROOT/surface/tests/libraries/word-spans/provider.vive') if case['provider'] else None
                options = ['--core-library',provider,'--core-query','compiled','--lake',lean] if provider else []
                prefix = subject+'-'+receiver
                api = decode(command(prefix+'-api',[python,'$VIVE_ROOT/surface/vive','api',source,
                                     '--entry',shape['entry'],*options]))
                same(api, artifact['api'], 'API command/artifact mismatch'); runtime.check_api(api,shape)
                same(command(prefix+'-emit',[python,'$VIVE_ROOT/surface/vive','emit-core-export',source,
                     '--entry',shape['entry'],'--calls',strategy,'--output',core,'--map',mapping,*options]), '',
                     'emission printed instead of publishing product')
                require(command(prefix+'-admit',['$VIVE_ROOT/core/.lake/build/bin/vive','check',core]).startswith('checked '),
                        'missing actual Core admission')
                declaration = decode(command(prefix+'-declarations',['$VIVE_ROOT/core/.lake/build/bin/declarations',core]))
                same(declaration, artifact['declarations'], 'declaration command/artifact mismatch')
                runtime.check_declaration(declaration,shape,metadata)
                require(type(artifact['core']) is str and bool(artifact['core']) and
                        type(artifact['mapping']) is dict and type(artifact['mapping'].get('mappings')) is list and
                        bool(artifact['mapping']['mappings']), 'missing raw Core/map artifact')
            expected_references.add(subject); require(subject in references, 'missing Reference observations')
            reference = references[subject]; same(reference['inputs'], rows, 'Reference input/oracle changed')
            if span:
                observed = decode(command(subject+'-reference',[lean,'env','lean','--run',
                    '$VIVE_ROOT/surface/tests/libraries/word-spans/SpanReference.lean',folder+'/reference.vive',
                    folder+'/reference-inputs.json','fault-sites']))
                sites = reference['fault_sites']
                unique(sites, lambda s:(s['entry'],s['source_procedure'],s['procedure'],s['location']), 'Fault mapping')
                same(observed['fault_sites'],sites,'Fault mapping command/summary mismatch')
                provider = '$RUN_ROOT/reference-provider.vive' if case['effects'] else '$VIVE_ROOT/surface/tests/libraries/word-spans/provider.vive'
                expected = [
                    reference_expected(row, shape, provider, sites, effects if case['effects'] else None, diagnostic)
                    for row in rows
                ]
                same(observed['observations'], expected, 'raw Reference values/Fault mapping differ')
            else:
                require(case['id'] == 'unreachable-word-helper' and len(rows) == 1, 'unexpected scalar-only prerequisite')
                observed = [decode(command(subject+'-reference',[lean,'env','lean','--run',
                    '$VIVE_ROOT/surface/tests/results/Reference.lean',folder+'/reference.vive','surface_export',
                    ','.join(map(str,rows[0]['inputs']))]))]
                expected = [dict(inputs=rows[0]['inputs'], **runtime.project(rows[0]['source'],shape),fault=None)]
                same(reference['fault_sites'], [], 'scalar observer has invented Fault map')
                same(observed,expected,'raw scalar Reference mismatch')
            same(reference['actual'],expected,'Reference summary differs from oracle')
            same(reference['expected'],expected,'Reference expected record differs from oracle')
            export_core = folder+('/native.vive' if case['effects'] else '/reference.vive')
            export = ['$VIVE_ROOT/core/.lake/build/bin/nativeC','export',export_core,'surface_export',runtime.SYMBOL]
            if case['effects']:
                command(subject+'-none-grant',export,1)
                command(subject+'-wrong-grant',export+['--trust-foreign-module',export_core],1)
                export += ['--trust-foreign-module','$RUN_ROOT/native-provider.vive']
            generated = command(subject+'-export',export)
            key = (subject,'native-C'); expected_artifacts.add(key)
            require(key in artifacts, 'missing native C/observer source')
            require(type(artifacts[key]['generated']) is str and bool(artifacts[key]['generated']) and
                    type(artifacts[key]['observer']) is str, 'missing raw native source text')
            same(artifacts[key]['generated'],generated,'C export command/artifact mismatch')
            same(artifacts[key]['observer'],runtime.render_observer(rows,shape),'native observer differs from input-only renderer')
            for mode, flags in runtime.MODES.items():
                binary = folder+'/'+mode+'.bin'
                command(subject+'-'+mode+'-build',['clang-18','-std=c11',*flags,
                    '-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-I','$VIVE_ROOT/core/runtime',
                    folder+'/observer.c','-Wl,--wrap=malloc','-Wl,--wrap=calloc','-Wl,--wrap=realloc','-Wl,--wrap=free','-o',binary])
                for placement in (('left','right') if span else ('none',)):
                    for index,row in enumerate(rows):
                        key = (subject,mode,placement,row['id']); expected_native.add(key)
                        require(key in native,'missing native runtime observation')
                        answer = decode(command('-'.join(key),[binary,str(index),placement]))
                        expected = dict(**runtime.project(row['source'],shape), trace=row.get('trace',[]),
                                        allocations=0,frees=0,unchanged_input=True if span else None)
                        same(answer,expected,'raw native observation differs from literal Source oracle')
                        same(native[key]['actual'],expected,'native summary differs from literal oracle')
                        same(native[key]['expected'],expected,'native expected record differs from literal oracle')
    same(sorted(commands),sorted(expected_commands),'missing/extra prerequisite command coverage')
    same(sorted(artifacts),sorted(expected_artifacts),'missing/extra prerequisite artifact coverage')
    same(sorted(references),sorted(expected_references),'missing/extra Reference subjects')
    same(sorted(native),sorted(expected_native),'missing/extra native observations')
    require(len(expected_commands) == 1379 and len(expected_artifacts) == 92 and
            len(expected_references) == 44 and len(expected_native) == 954,
            'authored prerequisite coverage changed')
    return dict(commands=len(commands),artifacts=len(artifacts),reference=160,native=954)


def rebase_imports(text, original, allowed, destination):
    """Preserve each import's exact file identity when moving emitted Core."""
    records, result = [], []
    for line in text.splitlines(keepends=True):
        if not line.startswith('import '):
            result.append(line); continue
        fields = line.split()
        require(len(fields) == 2, 'review non-file or multiple emitted imports')
        target = (original.parent/fields[1]).resolve()
        require(target in allowed and target.is_file(), 'unexpected/missing emitted provider import')
        relative = os.path.relpath(target, destination.parent)
        if not relative.startswith('.'):
            relative = './'+relative
        result.append('import '+relative+'\n')
        records.append(dict(original=fields[1], resolved=str(target), emitted=relative))
    require(len(records) == len(allowed), 'missing/duplicate emitted provider import')
    require({Path(r['resolved']) for r in records} == allowed, 'wrong emitted provider identities')
    return ''.join(result),records


def mutate_core(text, declaration, shape, metadata, control):
    """Locate one reviewed operation inside the actual checked public root."""
    runtime.check_declaration(declaration,shape,metadata)
    root = next(p for p in declaration['procedures'] if p['name'] == 'surface_export')
    outputs = root['formals'][len(shape['input_kinds']):]
    require(len(outputs) == 2 and shape['result_kind'] == 'tagged', 'mutation requires exact tag/payload shape')
    tag,payload = [slot['name'] for slot in outputs]
    lines = text.splitlines(keepends=True)
    starts = [i for i,line in enumerate(lines) if re.match(r'^proc surface_export\b',line)]
    require(len(starts) == 1, 'ambiguous public root source')
    first = starts[0]; ends = [i for i in range(first+1,len(lines)) if lines[i].strip() == 'end']
    require(bool(ends), 'unterminated public root'); last = ends[0]
    identity = control['id']
    if identity.startswith('skip-selected-'):
        success = identity == 'skip-selected-success-guard'
        target = 'read_at' if success else 'report_error'
        calls = [(i,re.fullmatch(r'\s*call '+target+r'\s+.+\s+->\s+(\w+)\s+(\w+)\s*',lines[i]))
                 for i in range(first+1,last)]
        calls = [(i,m) for i,m in calls if m]
        require(len(calls) == 1, 'ambiguous selected provider call')
        branch = calls[0][1].group(1 if success else 2)
        matches, label, segment = [],None,[]
        for index in range(first+1,last):
            line = lines[index].strip()
            if re.fullmatch(r'\w+:',line):
                label,segment = line[:-1],[]; continue
            match = re.fullmatch(r'le '+re.escape(payload)+r' 255 else (\w+)',line)
            if match and label == branch:
                require('set '+tag+' '+('1' if success else '0') in segment, 'guard not tied to selected result tag')
                matches.append((index,match.group(1)))
            segment.append(line)
        require(len(matches) == 1, 'ambiguous/missing selected payload upper guard')
        index,refused = matches[0]
        replacement = '  le '+payload+' 4294967295 else '+refused+'\n'
    else:
        returns = [i for i in range(first+1,last) if lines[i].strip() == 'return ok']
        require(len(returns) == 1, 'ambiguous/missing public success return')
        index = returns[0]
        if identity == 'lose-nonzero-error-field':
            replacement = '  set '+payload+' 0\n'+lines[index]
        else:
            require(identity == 'confuse-element-count-with-bytes', 'unknown Core mutation')
            replacement = '  mul '+payload+' '+payload+' 8\n'+lines[index]
    before = lines[index]; lines[index] = replacement
    changed = ''.join(lines); require(changed != text, 'mutation was empty')
    return changed,dict(line=index+1, original=before, changed=replacement, tag=tag, payload=payload)


def mutate_source(text):
    before = 'before:=step(1);result:=probe(step(3),words,step(mode));after:=step(4);return result;'
    after = 'later:=step(mode);before:=step(1);result:=probe(step(3),words,later);after:=step(4);return result;'
    require(text.count(before) == 1, 'ambiguous/missing frozen Source ordering anchor')
    return text.replace(before,after),dict(original=before,changed=after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--runtime',type=Path,required=True,help='complete passing runtime report.json')
    parser.add_argument('--artifacts',type=Path,required=True)
    args = parser.parse_args()
    out,lake,prior_path = args.artifacts.resolve(),args.lake.resolve(),args.runtime.resolve()
    out.mkdir(parents=True,exist_ok=False)
    prior_root = prior_path.parent
    report = dict(status='running',commands=[],artifacts=[],controls=[],core_admissions=0,
                  provider_admissions=0,authority_refusals=0,reference_observations=0,native_observations=0,
                  limits='Four admitted Core edits and one Source trace edit,each in both call styles. '
                         'Native O2/right only;not a host-negative,cross-optimizer,no-copy or performance theorem.')

    def git(*argv):
        return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()

    def norm(value):
        return str(value).replace(str(out),'$RUN_ROOT').replace(str(prior_root),'$RUNTIME_ROOT').replace(str(ROOT),'$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report,indent=2))+'\n'); path.replace(out/'report.json')

    dependencies = ['core','surface/compiler','surface/tools','surface/vive',
                    'surface/tests/cross_layer/processes.py',str(runtime.SCALAR_REFERENCE.relative_to(ROOT)),
                    str(runtime.BASELINE.relative_to(ROOT)),str(HERE.relative_to(ROOT))]

    def unchanged():
        require(git('rev-parse','HEAD') == report['source_revision'],'HEAD changed during mutation receiver')
        require(not git('status','--porcelain','--',*dependencies),'guarded mutation dependency dirty')

    def run(label,argv,code=0,cwd=ROOT):
        try:
            answer = run_process(argv,cwd=cwd,timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except BaseException as error:
            report['commands'].append(dict(label=label,argv=list(map(norm,argv)),outcome=type(error).__name__,
                stdout=norm(getattr(error,'stdout','') or ''),stderr=norm(getattr(error,'stderr','') or '')))
            save(); raise
        report['commands'].append(dict(label=label,argv=list(map(norm,argv)),returncode=answer.returncode,
                                       stdout=norm(answer.stdout),stderr=norm(answer.stderr))); save()
        require(answer.returncode == code,label+': '+str(answer.returncode)+' '+answer.stderr[-2200:])
        require(not answer.stderr if code == 0 else not answer.stdout,label+': wrong output stream')
        return answer.stdout if code == 0 else answer.stderr

    def admit(label,program,shape,metadata):
        result = run(label+'-admit',[CORE/'.lake/build/bin/vive','check',program])
        require(result.startswith('checked '),'missing mutation Core admission'); report['core_admissions'] += 1
        declaration = decode(run(label+'-declarations',[CORE/'.lake/build/bin/declarations',program]))
        runtime.check_declaration(declaration,shape,metadata)
        return declaration

    def emit(label,source,provider,strategy,program,shape):
        mapping = program.with_suffix('.map.json')
        options = ['--core-library',provider,'--core-query','compiled','--lake',lake] if provider else []
        api = decode(run(label+'-api',[sys.executable,ROOT/'surface/vive','api',source,'--entry','run',*options]))
        runtime.check_api(api,shape)
        run(label+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,'--entry','run',
            '--calls',strategy,'--output',program,'--map',mapping,*options])
        return api,decode(mapping.read_text())

    def observe(label,program,row,directory,shape,prediction):
        tape = directory/(label+'-inputs.json')
        inputs = dict(id=row['id'],procedure='surface_export',**{k:row[k] for k in ('backing','begin','end','inputs')})
        tape.write_text(json.dumps([inputs])+'\n')
        actual = decode(run(label+'-reference',[lake,'env','lean','--run',HERE/'SpanReference.lean',program,tape],cwd=CORE))
        wanted = dict(id=row['id'],**{k:prediction[k] for k in ('ok','words')},fault=None,allocations=0,
                      owners_created=0,owners_released=[],elements_held=0,byte_regions=[])
        same(actual,[wanted],'changed Reference prediction differs'); report['reference_observations'] += 1
        return actual,inputs

    def native(label,program,row,directory,shape,prediction,trace,provider=None):
        command = [CORE/'.lake/build/bin/nativeC','export',program,'surface_export',runtime.SYMBOL]
        if provider:
            for suffix,extra in (('none',[]),('wrong',['--trust-foreign-module',program])):
                error = run(label+'-'+suffix+'-grant',command+extra,code=1)
                require('requires host trust' in error,'wrong mutation foreign authority refusal'); report['authority_refusals'] += 1
            command += ['--trust-foreign-module',provider]
        generated = run(label+'-export',command)
        (directory/'generated.c').write_text(generated)
        observer = runtime.render_observer([row],shape); path = directory/'observer.c'; path.write_text(observer)
        binary = directory/'O2.bin'
        run(label+'-build',['clang-18','-std=c11',*runtime.MODES['O2'],
            '-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-I',CORE/'runtime',path,
            '-Wl,--wrap=malloc','-Wl,--wrap=calloc','-Wl,--wrap=realloc','-Wl,--wrap=free','-o',binary])
        answer = decode(run(label+'-native',[binary,0,'right']))
        wanted = dict(**{k:prediction[k] for k in ('ok','words')},trace=trace,allocations=0,frees=0,unchanged_input=True)
        same(answer,wanted,'changed native prediction differs'); report['native_observations'] += 1
        return answer,generated,observer

    save()
    try:
        report.update(source_revision=git('rev-parse','HEAD'),core_tools_built_from=git('rev-parse',args.core_tools_built_from),
                      plan_freeze=git('rev-parse',PLAN_FREEZE))
        unchanged(); require(not git('diff',report['core_tools_built_from'],report['source_revision'],'--','core'),
                             'Core differs from recorded tool build')
        freezes = [(PLAN_FREEZE,['mutations.json']), (runtime.SOURCE_FREEZE,['source-cases.json']),
            (runtime.SHAPE_FREEZE,['runtime-shapes.json']), (runtime.BEHAVIOR_FREEZE,['behavior.json','provider.vive']),
            (runtime.EFFECT_FREEZE,['effects.json']), (runtime.EFFECT_CORRECTION_FREEZE,['effect-corrections.json'])]
        report['frozen_inputs'] = []
        for freeze,names in freezes:
            revision = git('rev-parse',freeze)
            for name in names:
                path = HERE/name; relative = path.relative_to(ROOT).as_posix()
                require(subprocess.check_output(['git','show',revision+':'+relative],cwd=ROOT) == path.read_bytes(),
                        'changed mutation fixture '+name)
                report['frozen_inputs'].append(dict(path=relative,revision=revision))
        contract,metadata,effects,plan = (runtime.load('source-cases.json'),runtime.load('runtime-shapes.json'),
                                         runtime.load_effects(),runtime.load('mutations.json'))
        selected = campaigns(contract,metadata,effects,runtime.load('behavior.json'))
        by_case = unique(selected,lambda c:c['id'],'campaign')
        prior = decode(prior_path.read_text())
        report['prerequisite'] = validate_runtime(prior,selected,metadata,effects)
        same(prior['source_freeze'],git('rev-parse',runtime.SOURCE_FREEZE),'runtime Source freeze differs')
        same(prior['shape_freeze'],git('rev-parse',runtime.SHAPE_FREEZE),'runtime shape freeze differs')
        report['runtime_source'],report['runtime_tool_build'] = prior['source_revision'],prior['core_tools_built_from']
        for revision in (prior['source_revision'],prior['core_tools_built_from'],prior['candidate_source']):
            require(not git('diff',revision,report['source_revision'],'--','core','surface/compiler','surface/tools','surface/vive'),
                    'runtime/Source/Core dependency equality failed')
        require(not git('diff',prior['source_revision'],report['source_revision'],'--',
                        str((HERE/'run_runtime.py').relative_to(ROOT)),str((HERE/'SpanReference.lean').relative_to(ROOT)),
                        'surface/tests/cross_layer/processes.py',str(runtime.SCALAR_REFERENCE.relative_to(ROOT))),
                'executed runtime/observer dependency differs')
        retained = unique(prior['artifacts'],lambda a:(a['subject'],a['receiver']),'retained artifact')
        def original_norm(value):
            return str(value).replace(str(prior_root),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')
        for case in selected:
            for name,text in case['files'].items():
                same((prior_root/case['id']/name).read_text(),text,'retained Source input differs from frozen source')
            for strategy in ('inline','shared'):
                subject = case['id']+'-'+strategy
                folder = prior_root/case['id']/strategy
                if case['shape']['input_kinds'][:1] == ['span']:
                    tape = [dict(id=row['id'], procedure='surface_export',
                                 **{k:row[k] for k in ('backing','begin','end','inputs')}) for row in case['rows']]
                    same(decode((folder/'reference-inputs.json').read_text()), tape,
                         'retained Reference input tape differs from frozen inputs')
                for receiver in (('reference','native') if case['effects'] else ('reference',)):
                    artifact = retained[(subject,receiver)]
                    same(original_norm((folder/(receiver+'.vive')).read_text()),artifact['core'],'retained Core differs from receipt')
                    same(decode(original_norm((folder/(receiver+'.map.json')).read_text())),artifact['mapping'],
                         'retained map differs from receipt')
                artifact = retained[(subject,'native-C')]
                same(original_norm((folder/'generated.c').read_text()),artifact['generated'],'retained generated C differs')
                same((folder/'observer.c').read_text(),artifact['observer'],'retained native observer differs')
        for receiver in ('reference','native'):
            same((prior_root/(receiver+'-provider.vive')).read_text(),effects[receiver+'_provider'],'retained effect provider differs')
        run('clang-version',['clang-18','--version']); run('lean-version',[lake,'env','lean','--version'],cwd=CORE)
        providers = {'ordinary':HERE/'provider.vive'}
        for receiver in ('reference','native'):
            path = out/(receiver+'-provider.vive'); path.write_text(effects[receiver+'_provider']); providers[receiver] = path
        for kind,path in providers.items():
            require(run(kind+'-provider-admit',[CORE/'.lake/build/bin/vive','check',path]).startswith('checked '),
                    'missing provider admission'); report['provider_admissions'] += 1
        require(len(plan['core_mutants']) == 4 and len(plan['source_mutants']) == 1,'changed frozen mutation scope')
        unique(plan['core_mutants']+plan['source_mutants'],lambda c:c['id'],'mutation')
        for control in plan['core_mutants']:
            require(control['require_admitted'] is True and control['original'] != control['changed'], 'invalid Core witness contract')
            case = by_case[control['source_case']]; shape = case['shape']
            row = next(r for r in case['rows'] if r['id'] == control['observation'])
            same(runtime.project(row['source'],shape),control['original'],'mutation original differs from frozen Source')
            for strategy in ('inline','shared'):
                label = control['id']+'-'+strategy; directory = out/label; directory.mkdir()
                source = directory/'source.vive'; source.write_text(case['files']['source.vive'])
                original = directory/'original.vive'
                api,mapping = emit(label+'-original',source,providers['ordinary'],strategy,original,shape)
                declaration = admit(label+'-original',original,shape,metadata)
                program = directory/'mutant.vive'
                text,imports = rebase_imports(original.read_text(),original,{providers['ordinary']},program)
                retained_path = prior_root/case['id']/strategy/'reference.vive'
                retained_text,_ = rebase_imports(retained_path.read_text(),retained_path,{providers['ordinary']},program)
                same(text,retained_text,'fresh original emission differs from qualified product')
                changed,anchor = mutate_core(text,declaration,shape,metadata,control)
                program.write_text(changed)
                changed_declaration = admit(label+'-changed',program,shape,metadata)
                observed,inputs = observe(label,program,row,directory,shape,control['changed'])
                answer,generated,observer = native(label,program,row,directory,shape,control['changed'],[])
                require({k:answer[k] for k in ('ok','words')} != control['original'],'native missed changed Core witness')
                report['artifacts'].append(dict(subject=label,source=source.read_text(),raw_original=original.read_text(),
                    rebased_original=text,imports=imports,core=changed,anchor=anchor,api=api,mapping=mapping,
                    original_declarations=declaration,declarations=changed_declaration,generated=generated,observer=observer))
                report['controls'].append(dict(id=control['id'],strategy=strategy,kind='admitted-Core-edit',inputs=inputs,
                    original=control['original'],changed=control['changed'],reference=observed,native=answer,detected=True))
                unchanged(); save()
        control = plan['source_mutants'][0]
        require(control['require_admitted'] is True and control['reference_values_unchanged'] is True,'invalid Source witness contract')
        case = by_case['effects-'+control['source_case']]; shape = case['shape']
        row = next(r for r in case['rows'] if r['id'] == control['observation'])
        same(dict(**runtime.project(row['source'],shape),trace=row['trace']),control['original'],'Source mutation original differs')
        same({k:control['changed'][k] for k in ('ok','words')},runtime.project(row['source'],shape),'trace-only edit changes predicted value')
        require(control['changed']['trace'] != control['original']['trace'],'trace mutation has no detection')
        changed_source,anchor = mutate_source(case['files']['source.vive'])
        for strategy in ('inline','shared'):
            label = control['id']+'-'+strategy; directory = out/label; directory.mkdir()
            source = directory/'source.vive'; source.write_text(changed_source)
            programs = {}
            products = []
            for receiver in ('reference','native'):
                program = directory/(receiver+'.vive'); programs[receiver] = program
                api,mapping = emit(label+'-'+receiver,source,providers[receiver],strategy,program,shape)
                declaration = admit(label+'-'+receiver,program,shape,metadata)
                products.append(dict(receiver=receiver,api=api,mapping=mapping,core=program.read_text(),declarations=declaration))
            observed,inputs = observe(label,programs['reference'],row,directory,shape,control['changed'])
            answer,generated,observer = native(label,programs['native'],row,directory,shape,control['changed'],
                                               control['changed']['trace'],providers['native'])
            require(answer['trace'] != control['original']['trace'],'native missed trace-only Source edit')
            report['artifacts'].append(dict(subject=label,original_source=case['files']['source.vive'],source=changed_source,
                anchor=anchor,products=products,generated=generated,observer=observer))
            report['controls'].append(dict(id=control['id'],strategy=strategy,kind='admitted-Source-edit',inputs=inputs,
                original=control['original'],changed=control['changed'],reference=observed,native=answer,
                reference_values_unchanged=True,detected=True))
            unchanged(); save()
        same([report[k] for k in ('core_admissions','provider_admissions','authority_refusals',
                                  'reference_observations','native_observations')],[20,3,4,10,10], 'mutation coverage differs')
        require(len(report['controls']) == len(report['artifacts']) == 10,'missing/extra mutation controls')
        unique(report['controls'],lambda r:(r['id'],r['strategy']),'mutation control')
        unchanged(); report['status'] = 'passed-bounded-admitted-mutations'; save()
        print('PASS:8 admitted Core edits/2 Source trace edits;10 Reference/10 native witnesses')
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error)); save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            raise
        print('FAIL:',error,file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
