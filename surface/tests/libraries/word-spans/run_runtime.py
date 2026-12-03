#!/usr/bin/env python3
"""Replay frozen Words Source outcomes and effects through real Core/native tools.

Host-negative, mutation and editor qualification are separate gates. Shape and
behavior oracles are authored fixtures; compiler output cannot select their width.
"""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.fault_diagnostics import FaultDiagnostic
from surface.tests.cross_layer.processes import run_process

SHAPE_FREEZE = '144130162'
SOURCE_FREEZE = 'a90fe09f6'
BEHAVIOR_FREEZE = '2d46327e5'
EFFECT_FREEZE = 'c1a7a2bda'
EFFECT_CORRECTION_FREEZE = 'c93018c91'
SYMBOL = 'vive_words_runtime'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
SCALAR_REFERENCE = ROOT/'surface/tests/results/Reference.lean'
BASELINE = ROOT/'docs/research/results/readonly-word-spans/source-baseline.json.gz'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def load(name):
    return json.loads((HERE/name).read_text())


def load_effects():
    effects = load('effects.json')
    record = load('effect-corrections.json')
    require(effects['format'] == 'word-span-effect-contract-1' and record['original_freeze'] == EFFECT_FREEZE,
            'unreviewed effect correction contract')
    correction = record['correction']
    for receiver in ('native_provider','reference_provider'):
        require(effects[receiver].count(correction['from']) == 1, 'ambiguous effect-provider correction')
        original = effects[receiver]
        effects[receiver] = original.replace(correction['from'], correction['to'])
        require(len(original.splitlines()) == len(effects[receiver].splitlines()), 'effect Fault anchors moved')
    return effects


def project(observation, shape):
    """Encode the frozen Source contract, never the observed compiler width."""
    outcome, payload = observation['outcome'], observation['payload']
    if outcome in ('entry-domain-trap', 'argument-domain-trap', 'result-domain-trap', 'fault'):
        same(payload, [], 'trapped/Fault oracle publishes a Source payload')
        return dict(ok=False, words=[])
    require(outcome in ('ok', 'err'), 'unknown Source outcome')
    if shape['result_kind'] == 'tagged':
        require(len(payload) <= 1 and all(type(x) is int and 0 <= x < 2**64 for x in payload),
                'invalid tagged Source oracle')
        return dict(ok=True, words=[0 if outcome == 'err' else 1, *payload, *([0] if not payload else [])])
    require(outcome == 'ok' and len(payload) == 1, 'non-tagged Source error/arity')
    value = payload[0]
    if shape['result_kind'] == 'bool':
        require(type(value) is bool, 'Bool Source oracle must be a Boolean')
        value = int(value)
    else:
        require(shape['result_kind'] == 'scalar' and type(value) is int and 0 <= value < 2**64,
                'invalid scalar Source oracle')
    return dict(ok=True, words=[value])


def fault_site(text, procedure):
    """Bind a diagnostic to frozen provider text before observing execution."""
    current, sites = None, []
    for number, line in enumerate(text.splitlines(), 1):
        fields = line.split()
        if fields[:1] == ['proc']:
            current = fields[1]
        elif fields[:2] == ['private', 'proc']:
            current = fields[2]
        elif fields == ['fault'] and current == procedure:
            sites.append(number)
    require(len(sites) == 1, 'ambiguous/missing frozen Fault anchor')
    return dict(procedure=procedure, line=sites[0])


def check_declaration(interface, shape, metadata):
    found = [p for p in interface['procedures'] if p['name'] == 'surface_export']
    require(len(found) == 1, 'missing/ambiguous emitted public root')
    root = found[0]
    require(not root['params'] and not root['keyParams'] and not root['orderParams'], 'unexpected generic root')
    wanted = [dict(ty={'kind': k}, **metadata['input_mask']) for k in shape['input_kinds']]
    wanted += [dict(ty={'kind': metadata['output_kind']}, **metadata['output_mask'])
               for _ in shape['output_fields']]
    actual = [{key: slot[key] for key in ('ty', 'entry', 'ok', 'err')} for slot in root['formals']]
    same(actual, wanted, shape['id']+': generated Core kinds/arity/occupancy differ from authored ABI')
    for slot in root['formals']:
        require(all(slot.get(key) is None for key in ('loanFrom', 'loanFromAny', 'pairedFrom')),
                'unexpected returned-loan dependency')


def check_api(api, shape):
    same(api['profile'], shape['expected_profile'], 'wrong selected Source API profile')
    require(set(api['functions']) == {shape['entry']}, 'API did not select exact root')
    fn = api['functions'][shape['entry']]
    require(len(fn['parameters']) == len(shape['input_kinds']), 'logical Source input arity changed')
    for (name, kind), wanted in zip(fn['parameters'], shape['input_kinds']):
        if wanted == 'span':
            require(kind == 'Words' and fn.get('access', {}).get(name) == 'view', 'Words lost explicit view contract')
        else:
            require(wanted == 'word' and kind in api['domains'], 'runtime scalar lost its declared domain')
    if shape['result_kind'] == 'tagged':
        require(fn['result'] in api.get('sums', {}), 'missing named Source result')
        variants = api['sums'][fn['result']]
        same([v[0] for v in variants], ['Err', 'Ok'], 'frozen result order changed')
        require(max(len(v[1]) for v in variants) == 1, 'Source result no longer has one payload carrier')
    elif shape['result_kind'] == 'bool':
        same(fn['result'], 'Bool', 'Source Bool became another result kind')
    else:
        require(fn['result'] in api['domains'], 'Source scalar result lost domain')


def validate_admission(data, contract, phase, source_freeze):
    """Bind all prerequisite jobs to their actual mandatory command receipts."""
    require(data['status'] == 'passed-'+phase+'-admission-only' and data['phase'] == phase and
            data['source_freeze'] == source_freeze, 'wrong admission prerequisite')
    jobs = [(c, False) for c in contract['cases']]
    jobs += [(c, True) for c in contract['cases'] if c.get('check_again_with_unused_provider')]
    records = {r['id']: r for r in data['cases']}
    commands = {r['label']: r for r in data['commands']}
    job_ids = {c['id']+('-unused-provider' if unused else '') for c, unused in jobs}
    require(len(records) == len(data['cases']) == len(jobs) == 72 and set(records) == job_ids,
            'missing/duplicate admission jobs')
    require(len(commands) == len(data['commands']), 'duplicate admission command label')
    required, raw_ids, admissions = {'provider-admit': 0}, set(), 0
    for case, unused in jobs:
        id = case['id']+('-unused-provider' if unused else '')
        record, expected = records[id], case[phase]
        checked = expected['status'] == 'checked'
        same(record['case_id'], case['id'], 'admission case identity changed')
        same(record['unused_provider'], unused, 'admission provider variant changed')
        same(record['expected'], expected, 'admission expected contract changed')
        same(record['check']['status'], expected['status'], 'admission check disagrees')
        if not checked and expected.get('code'):
            same(record['check']['diagnostic']['code'], expected['code'], 'admission diagnostic changed')
        required[id+'-check'] = 0 if checked else 2
        products = record['products']
        require(len(products) == (2 if checked else 0), 'admission product count differs')
        if checked:
            require({p['strategy'] for p in products} == {'inline', 'shared'} and
                    all(p['core'] and p['mapping']['mappings'] for p in products), 'admission products incomplete')
            same(record['api']['profile'], case['expected_profile'], 'selected admission profile differs')
            same(record['check']['profile'], case.get('expected_check_profile', case['expected_profile']),
                 'whole-unit admission profile differs')
            required[id+'-api'] = 0
        for strategy in ('inline', 'shared'):
            required[id+'-'+strategy] = 0 if checked else 2
            if checked:
                required[id+'-'+strategy+'-Core'] = 0
                admissions += 1
        if 'provider_src' in case:
            required[id+'-provider-admit'] = 0
        if (case['candidate']['status'] == 'checked' and
                case.get('expected_check_profile', case.get('expected_profile')) == 'scalar-0-readonly-words'):
            raw_ids.add(id)
            if case['provider'] or unused:
                required[id+'-raw-query'] = 0
    require(set(commands) == set(required), 'missing/extra admission command receipts')
    same(data['core_admissions'], admissions, 'admission count differs from executed obligations')
    for label, code in required.items():
        row = commands[label]
        require('outcome' not in row, 'unfinished admission command')
        same(row['returncode'], code, 'wrong admission command exit: '+label)
        require(not row['stderr'] if code == 0 else not row['stdout'], 'wrong admission command stream')
        if label.endswith(('-Core', '-provider-admit')) or label == 'provider-admit':
            require(row['stdout'].startswith('checked '), 'missing actual Core admission receipt')
    for id, record in records.items():
        code = required[id+'-check']
        same(json.loads(commands[id+'-check']['stdout' if code == 0 else 'stderr']), record['check'],
             'admission check command/summary disagree')
        if code == 0:
            same(json.loads(commands[id+'-api']['stdout']), record['api'], 'admission API command/summary disagree')
        for strategy in ('inline', 'shared'):
            row = commands[id+'-'+strategy]
            if code:
                same(json.loads(row['stderr'])['diagnostic']['code'], record['check']['diagnostic']['code'],
                     'admission check/emission refusal differs')
            else:
                same(row['stdout'], '', 'emission unexpectedly printed instead of writing product')
    raw = {r['id']: r for r in data['raw_controls']}
    require(len(raw) == len(data['raw_controls']) == 23 and set(raw) == raw_ids and
            all(type(r.get('code')) is str and r['code'] for r in raw.values()), 'raw prerequisite incomplete')
    return records, raw


def validate_candidate(prior, baseline, contract, source_freeze):
    records, raw = validate_admission(prior, contract, 'candidate', source_freeze)
    originals, original_raw = validate_admission(baseline, contract, 'baseline', source_freeze)
    same(raw, original_raw, 'raw/internal exact refusal codes changed')
    by_id = {c['id']: c for c in contract['cases']}
    for id, row in records.items():
        case = by_id[row['case_id']]
        if case.get('preserve_api_from_baseline'):
            same(row['api'], originals[id]['api'], 'old API/fingerprint differs from baseline')
        if case.get('preserve_emission_from_baseline'):
            same(row['products'], originals[id]['products'], 'old Core/map products differ from baseline')


C_OBSERVER = r'''#define _GNU_SOURCE
#include "generated.c"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
_Static_assert(sizeof(uint64_t)==8 && sizeof(size_t)==8 && sizeof(void*)==8,
               "receiver requires the recorded Linux 64-bit word ABI");
#define HAS_SPAN @HAS_SPAN@
#define OUTPUT_WORDS @OUTPUT_WORDS@
typedef struct { size_t count; uint64_t words[@MAX_WORDS@]; uint64_t scalar; } Input;
static const Input inputs[] = {
@INPUT_ROWS@
};
static uint64_t trace[64];
static size_t trace_count, allocations, frees;
static bool trace_overflow, watching;
void *__real_malloc(size_t);
void *__real_calloc(size_t,size_t);
void *__real_realloc(void*,size_t);
void __real_free(void*);
void *__wrap_malloc(size_t n) { if(watching) allocations++; return __real_malloc(n); }
void *__wrap_calloc(size_t n,size_t s) { if(watching) allocations++; return __real_calloc(n,s); }
void *__wrap_realloc(void *p,size_t n) { if(watching) allocations++; return __real_realloc(p,n); }
void __wrap_free(void *p) { if(watching) frees++; __real_free(p); }
bool vive_position_stamp(uint64_t value,uint64_t *result) {
  if(trace_count==64) trace_overflow=true; else trace[trace_count++]=value;
  *result=value==8?10:value; return value!=7;
}
int main(int argc,char **argv) {
  if(argc!=3 || !argv[1][0] || argv[1][0]=='-') return 2;
  errno=0; char *end;
  unsigned long long selected=strtoull(argv[1],&end,10);
  if(errno || *end || selected>=sizeof(inputs)/sizeof(inputs[0])) return 2;
  const Input *row=&inputs[selected];
  uint8_t *region=NULL; uint64_t *data=NULL; size_t page=0;
  if(HAS_SPAN) {
    if(strcmp(argv[2],"left") && strcmp(argv[2],"right")) return 2;
    long n=sysconf(_SC_PAGESIZE); if(n<=0 || row->count>(size_t)n/sizeof(uint64_t)) return 2;
    page=(size_t)n;
    region=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if(region==MAP_FAILED || mprotect(region+page,page,PROT_READ|PROT_WRITE)) return 3;
    data=(uint64_t *)(region+(!strcmp(argv[2],"left")?page:2*page-row->count*sizeof(uint64_t)));
    for(size_t i=0;i<row->count;i++) data[i]=row->words[i];
    if(mprotect(region+page,page,PROT_READ)) return 3;
  } else if(strcmp(argv[2],"none")) return 2;
  uint64_t output[OUTPUT_WORDS];
  for(size_t i=0;i<OUTPUT_WORDS;i++) output[i]=UINT64_MAX-i;
  watching=true;
  bool ok=@CALL@;
  watching=false;
  if(!ok) for(size_t i=0;i<OUTPUT_WORDS;i++) if(output[i]!=UINT64_MAX-i) return 4;
  if(trace_overflow || allocations || frees) return 5;
  if(HAS_SPAN) for(size_t i=0;i<row->count;i++) if(data[i]!=row->words[i]) return 6;
  printf("{\"ok\":%s,\"words\":[",ok?"true":"false");
  if(ok) for(size_t i=0;i<OUTPUT_WORDS;i++) printf("%s%" PRIu64,i?",":"",output[i]);
  printf("],\"trace\":[");
  for(size_t i=0;i<trace_count;i++) printf("%s%" PRIu64,i?",":"",trace[i]);
  printf("],\"allocations\":%zu,\"frees\":%zu,\"unchanged_input\":%s}\n",
         allocations,frees,HAS_SPAN?"true":"null");
  if(region && munmap(region,3*page)) return 3;
  return 0;
}
'''


def render_observer(rows, shape):
    require(bool(rows), 'native observer needs at least one input row')
    has_span = shape['input_kinds'][:1] == ['span']
    require(shape['input_kinds'] in (['span'], ['span', 'word'], ['word']), 'unsupported functional ABI')
    active, scalars = [], []
    for row in rows:
        values = row.get('backing', [])
        first, last = row.get('begin', 0), row.get('end', len(values))
        require(type(first) is int and type(last) is int and 0 <= first <= last <= len(values), 'invalid host subarray')
        require(all(type(x) is int and 0 <= x < 2**64 for x in values+row['inputs']), 'invalid host word')
        require(len(row['inputs']) == len(shape['input_kinds'])-int(has_span), 'input scalar arity differs from shape')
        active.append(values[first:last])
        scalars.append(row['inputs'][0] if row['inputs'] else 0)
    inputs = []
    for words, scalar in zip(active, scalars):
        constants = ','.join('UINT64_C('+str(x)+')' for x in words) or '0'
        inputs.append('  {'+str(len(words))+',{'+constants+'},UINT64_C('+str(scalar)+')}')
    arguments = (['data', 'row->count'] if has_span else [])
    if shape['input_kinds'][-1:] == ['word']:
        arguments.append('row->scalar')
    arguments.extend('&output['+str(i)+']' for i in range(len(shape['output_fields'])))
    replacements = {'HAS_SPAN': str(int(has_span)), 'OUTPUT_WORDS': str(len(shape['output_fields'])),
        'MAX_WORDS': str(max(1, *map(len, active))), 'INPUT_ROWS': ',\n'.join(inputs),
        'CALL': SYMBOL+'('+','.join(arguments)+')'}
    text = C_OBSERVER
    for key, value in replacements.items():
        text = text.replace('@'+key+'@', value)
    require('@' not in text, 'unexpanded native observer template')
    return text


def expected_reference(row, shape, provider, sites, diagnostic=FaultDiagnostic.AUTHORED):
    projected = project(row['source'], shape)
    fault = row.get('fault_anchor') if row['source']['outcome'] == 'fault' else None
    require(row['source']['outcome'] != 'fault' or fault is not None, 'missing frozen Fault anchor')
    message = None
    if fault:
        location = str(provider)+':'+str(fault['line'])
        matches = [site for site in sites if site['entry']=='surface_export' and
                   site['source_procedure']==fault['procedure'] and site['location']==location]
        require(len(matches)==1 and bool(matches[0]['procedure']), 'ambiguous or missing checked Fault identity')
        message = diagnostic.message(matches[0])
    return dict(id=row['id'], **projected, fault=message, allocations=0, owners_created=0,
                owners_released=[], elements_held=0, byte_regions=[])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--candidate', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    report = dict(status='running', source_revision=revision, core_tools_built_from=build,
        fault_diagnostic=FaultDiagnostic.AUTHORED,
        source_freeze=git('rev-parse', SOURCE_FREEZE), shape_freeze=git('rev-parse', SHAPE_FREEZE),
        commands=[], programs=[], artifacts=[], reference=[], native=[], provider_admissions=0,
        core_admissions=0, authority_refusals=0, reference_observations=0, native_observations=0,
        host_negative_qualification='not-run', mutation_qualification='not-run', editor_qualification='not-run',
        limits='Finite functional Source histories and scripted native effects. Scalar placement has no span. '
               'No host-negative/mutation/editor gate,universal no-copy,performance or native theorem.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed during runtime receiver')
        fixtures = [str((HERE/name).relative_to(ROOT)) for name in (
            'run_runtime.py','runtime-shapes.json','source-cases.json','behavior.json',
            'effects.json','effect-corrections.json','provider.vive','SpanReference.lean')]
        require(not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools',
            'surface/vive', *fixtures, str(SCALAR_REFERENCE.relative_to(ROOT)),
            str(BASELINE.relative_to(ROOT)), 'surface/tests/cross_layer/processes.py'), 'guarded receiver dependencies dirty')

    def run(label, argv, code=0, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=list(map(norm, argv)), outcome='timeout',
                                           stdout=norm(error.stdout or ''), stderr=norm(error.stderr or '')))
            save(); raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        require(result.returncode == code, label+': '+str(result.returncode)+' '+result.stderr[-2400:])
        require(not result.stderr if code == 0 else not result.stdout, label+': unexpected output stream')
        return result.stdout if code == 0 else result.stderr


    save()
    try:
        unchanged(); require(not git('diff', build, revision, '--', 'core'), 'Core differs from recorded tool build')
        freezes = {SOURCE_FREEZE: ['source-cases.json'], BEHAVIOR_FREEZE: ['behavior.json', 'provider.vive'],
                   EFFECT_FREEZE: ['effects.json'], SHAPE_FREEZE: ['runtime-shapes.json'],
                   EFFECT_CORRECTION_FREEZE: ['effect-corrections.json']}
        for freeze, names in freezes.items():
            for name in names:
                path = HERE/name
                require(subprocess.check_output(['git', 'show', freeze+':'+path.relative_to(ROOT).as_posix()],
                    cwd=ROOT) == path.read_bytes(), 'changed frozen fixture '+name)
        contract, metadata, effects = load('source-cases.json'), load('runtime-shapes.json'), load_effects()
        report['effect_provider_correction'] = load('effect-corrections.json')
        by_id = {r['id']: r for r in load('behavior.json')['cases']}
        require(len(by_id) == 43, 'missing/duplicate behavior IDs')
        source_cases = {r['id']: r for r in contract['cases']}
        shapes = {r['id']: r for r in metadata['programs']}
        require(len(source_cases) == len(contract['cases']) == 63 and len(shapes) == len(metadata['programs']) == 34,
                'missing/duplicate Source or shape IDs')
        same(sorted(r['case'] for r in shapes.values() if r['corpus'] == 'source-cases.json'),
             sorted(r['id'] for r in source_cases.values() if r['candidate']['status'] == 'checked'), 'shape coverage changed')

        # Candidate files are not reused: all runtime programs below are emitted fresh.
        prior = json.loads(args.candidate.read_text())
        baseline = json.loads(gzip.decompress(BASELINE.read_bytes()))
        validate_candidate(prior, baseline, contract, report['source_freeze'])
        require(not git('diff', prior['source_revision'], revision, '--', 'core', 'surface/compiler', 'surface/tools',
                        'surface/vive'), 'candidate compiler/Core differs from runtime sources')
        report['candidate_source'] = prior['source_revision']
        run('clang-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        providers = {'ordinary': HERE/'provider.vive'}
        for kind in ('reference', 'native'):
            path = out/(kind+'-provider.vive'); path.write_text(effects[kind+'_provider']); providers[kind] = path
        for kind, path in providers.items():
            run(kind+'-provider-admit', [CORE/'.lake/build/bin/vive', 'check', path]); report['provider_admissions'] += 1

        campaigns = []
        for case in contract['cases']:
            if case['candidate']['status'] != 'checked':
                continue
            shape = shapes[case['id']]
            rows = []
            for id in case['observation_ids']:
                original = by_id[id]
                row = {k: original[k] for k in ('id', 'backing', 'begin', 'end', 'inputs', 'source')}
                if row['source']['outcome'] == 'fault':
                    row['fault_anchor'] = original['core']['fault']
                    same(row['fault_anchor'], fault_site(providers['ordinary'].read_text(), 'fault_read'), 'Fault anchor moved')
                rows.append(row)
            rows += case.get('literal_observations', [])
            same(bool(rows), shape['runtime_rows'], 'shape runtime selection differs')
            if rows:
                campaigns.append(dict(id=case['id'], files=case['files'], provider=case['provider'], shape=shape, rows=rows, effects=False))
        for case in effects['cases']:
            rows = [dict(id=r['id'], backing=r['backing'], begin=0, end=len(r['backing']), inputs=r['inputs'],
                         source=dict(outcome=r['outcome'], payload=r['payload']), trace=r['trace']) for r in case['observations']]
            campaigns.append(dict(id='effects-'+case['id'], files={'source.vive': case['source']}, provider=True,
                shape=shapes['effects-'+case['id']], rows=rows, effects=True))
        require(len(campaigns) == 22 and sum(len(c['rows']) for c in campaigns) == 80, 'runtime campaign coverage changed')

        for campaign in campaigns:
            shape, rows = campaign['shape'], campaign['rows']
            require(len({r['id'] for r in rows}) == len(rows), 'duplicate runtime history')
            directory = out/campaign['id']; directory.mkdir()
            for name, text in campaign['files'].items():
                path = directory/name; require(path.resolve().is_relative_to(directory), 'Source path escapes fixture')
                path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
            source = directory/'source.vive'
            has_span = shape['input_kinds'][:1] == ['span']
            report['programs'].append(dict(id=campaign['id'], shape=shape, histories=len(rows), effects=campaign['effects']))
            for strategy in ('inline', 'shared'):
                label = campaign['id']+'-'+strategy; artifact = directory/strategy; artifact.mkdir()
                programs, selected = {}, {}
                for receiver in ('reference', 'native'):
                    provider = providers[receiver if campaign['effects'] else 'ordinary'] if campaign['provider'] else None
                    selected[receiver] = provider
                    if receiver == 'native' and not campaign['effects']:
                        programs[receiver] = programs['reference']; continue
                    program, mapping = artifact/(receiver+'.vive'), artifact/(receiver+'.map.json')
                    options = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake] if provider else []
                    api = json.loads(run(label+'-'+receiver+'-api', [sys.executable, ROOT/'surface/vive', 'api', source,
                        '--entry', shape['entry'], *options])); check_api(api, shape)
                    run(label+'-'+receiver+'-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export', source,
                        '--entry', shape['entry'], '--calls', strategy, '--output', program, '--map', mapping, *options])
                    run(label+'-'+receiver+'-admit', [CORE/'.lake/build/bin/vive', 'check', program]); report['core_admissions'] += 1
                    interface = json.loads(run(label+'-'+receiver+'-declarations', [CORE/'.lake/build/bin/declarations', program]))
                    check_declaration(interface, shape, metadata)
                    programs[receiver] = program
                    report['artifacts'].append(dict(subject=label, receiver=receiver, api=api, core=program.read_text(),
                        mapping=json.loads(mapping.read_text()), declarations=interface))

                if has_span:
                    tape = [{k: row[k] for k in ('id', 'backing', 'begin', 'end', 'inputs')} for row in rows]
                    for row in tape:
                        row['procedure'] = 'surface_export'
                    path = artifact/'reference-inputs.json'; path.write_text(json.dumps(tape)+'\n')
                    observed = json.loads(run(label+'-reference', [lake, 'env', 'lean', '--run', HERE/'SpanReference.lean',
                        programs['reference'], path, 'fault-sites'], cwd=CORE))
                    actual, sites = observed['observations'], observed['fault_sites']
                    expected = []
                    for row in rows:
                        row = dict(row)
                        if campaign['effects'] and row['source']['outcome'] == 'fault':
                            row['fault_anchor'] = fault_site(effects['reference_provider'], 'probe')
                        expected.append(expected_reference(row, shape, selected['reference'], sites))
                    same(actual, expected, label+': Source/Reference observations differ')
                else:
                    require(campaign['id'] == 'unreachable-word-helper' and len(rows) == 1, 'unplanned scalar-only runtime case')
                    row = rows[0]
                    actual = [json.loads(run(label+'-reference', [lake, 'env', 'lean', '--run', SCALAR_REFERENCE,
                        programs['reference'], 'surface_export', ','.join(map(str, row['inputs']))], cwd=CORE))]
                    expected = [dict(inputs=row['inputs'], **project(row['source'], shape), fault=None)]
                    same(actual, expected, 'scalar-only Source/Reference mismatch')
                report['reference'].append(dict(subject=label, inputs=rows, actual=actual, expected=expected,
                    fault_sites=sites if has_span else [],
                    counters='span observer' if has_span else 'scalar observer:values/fault only'))
                report['reference_observations'] += len(rows)

                command = [CORE/'.lake/build/bin/nativeC', 'export', programs['native'], 'surface_export', SYMBOL]
                if campaign['effects']:
                    for grant, path in [('none', None), ('wrong', programs['native'])]:
                        error = run(label+'-'+grant+'-grant', command+(['--trust-foreign-module', path] if path else []), code=1)
                        require('requires host trust' in error, 'wrong authority refusal'); report['authority_refusals'] += 1
                    command += ['--trust-foreign-module', selected['native']]
                generated = run(label+'-export', command)
                (artifact/'generated.c').write_text(generated)
                observer = render_observer(rows, shape); path = artifact/'observer.c'; path.write_text(observer)
                report['artifacts'].append(dict(subject=label, receiver='native-C', generated=generated, observer=observer))
                for mode, flags in MODES.items():
                    binary = artifact/(mode+'.bin')
                    run(label+'-'+mode+'-build', ['clang-18', '-std=c11', *flags,
                        '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types', '-I', CORE/'runtime',
                        path, '-Wl,--wrap=malloc', '-Wl,--wrap=calloc', '-Wl,--wrap=realloc', '-Wl,--wrap=free', '-o', binary])
                    for placement in (('left', 'right') if has_span else ('none',)):
                        for index, row in enumerate(rows):
                            answer = json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'], [binary, index, placement]))
                            expected_native = dict(**project(row['source'], shape), trace=row.get('trace', []),
                                                   allocations=0, frees=0, unchanged_input=True if has_span else None)
                            same(answer, expected_native, label+': native value/effect/publication mismatch')
                            report['native'].append(dict(subject=label, mode=mode, placement=placement,
                                                         case=row['id'], actual=answer, expected=expected_native))
                            report['native_observations'] += 1
                    unchanged(); save()
        require(report['reference_observations'] == 160 and report['native_observations'] == 954,
                'functional execution coverage differs from authored scope')
        unchanged(); report['status'] = 'passed-bounded-source-runtime'; save()
        print('PASS:', report['reference_observations'], 'Reference /', report['native_observations'],
              'native functional observations;', report['authority_refusals'], 'authority refusals')
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__+': '+str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        print('FAIL:', error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
