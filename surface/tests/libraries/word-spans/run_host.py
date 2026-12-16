#!/usr/bin/env python3
"""Qualify the frozen, selected-target Words host boundary without inventing live backing."""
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
HOST_FREEZE = 'ecd07d4be'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

SETUPS = ('ordinary', 'null-empty', 'unaligned-empty', 'null-nonempty',
          'unaligned-nonempty', 'count-overflow', 'address-wrap', 'null-tag',
          'null-payload', 'tag-input-alias', 'payload-input-alias', 'output-alias',
          'adjacent-result', 'guard-left', 'guard-right', 'wide')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def header(plan):
    lines = ['#include <stdbool.h>', '#include <stddef.h>', '#include <stdint.h>']
    for program in plan['programs']:
        arguments = ['const uint64_t *', 'size_t']
        if program['input_kinds'] == ['span', 'word']:
            arguments.append('uint64_t')
        else:
            same(program['input_kinds'], ['span'], 'unsupported authored host shape')
        same(program['output_fields'], ['tag', 'payload'], 'host outputs changed')
        lines.append('bool '+program['symbol']+'('+','.join(arguments+['uint64_t *', 'uint64_t *'])+');')
    return '\n'.join(lines)+'\n'


def reviewed_wrapper(generated, symbol):
    """Refuse an unreviewed guard layout before exposing invalid host inputs.

    This intentionally accepts only the inspected renderer shape, in addition
    to binding the entire Core implementation to the reviewed revision. It is
    not a C safety proof or an adaptive guess at an equivalent new ABI.
    """
    starts = list(re.finditer(r'\bbool '+re.escape(symbol)+r'\([^;{}]*\)\s*\{', generated))
    require(len(starts) == 1, 'ambiguous/missing generated host definition')
    start = starts[0].end(); depth, finish = 1, start
    while finish < len(generated) and depth:
        depth += (generated[finish] == '{') - (generated[finish] == '}')
        finish += 1
    require(depth == 0, 'unterminated generated wrapper')
    body = generated[start:finish-1]
    marker = 'vv_span x0 = { p0, n0 };'
    require(body.count(marker) == 1, 'unreviewed host descriptor construction')
    prefix = body.split(marker)[0]
    compact = re.sub(r'\s+', '', prefix)
    for result in ('result0', 'result1'):
        require('if(!vv_byte_range_valid('+result+',sizeof*'+result+'))returnfalse;' in compact,
                'missing pre-body result range check')
    require('if(vv_byte_ranges_overlap(result0,sizeof*result0,result1,sizeof*result1))returnfalse;' in compact,
            'missing pre-body result separation check')
    require(re.search(r'if\(!vv_word_span_(?:size|required)\(p0,n0,(?:UINT64_C\([0-9]+\),)?&b0\)\)returnfalse;', compact),
            'missing pre-body span count/alignment check')
    require('if(!vv_byte_range_valid(p0,b0)||vv_byte_ranges_overlap(p0,b0,result0,sizeof*result0)||'
            'vv_byte_ranges_overlap(p0,b0,result1,sizeof*result1))returnfalse;' in compact,
            'missing pre-body span range/output separation checks')
    calls = set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', prefix))
    require(calls <= {'if', 'sizeof', 'UINT64_C', 'vv_rt_word_span_size', 'vv_rt_word_span_required',
                     'vv_byte_range_valid', 'vv_byte_ranges_overlap'}, 'unexpected call before host preflight')
    return prefix


OBSERVER = r'''#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "expected.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#if !defined(__linux__) || !defined(__x86_64__)
#error "host controls require the reviewed Linux x86_64 target"
#endif
_Static_assert(sizeof(uint64_t)==8 && _Alignof(uint64_t)==8 && sizeof(size_t)==8 &&
               sizeof(uintptr_t)==8 && sizeof(void*)==8, "reviewed LP64 host representation required");
typedef struct { const char *id; unsigned program, setup; uint64_t scalar; } Row;
static const Row rows[] = {
@ROWS@
};
static uint64_t trace[32];
static size_t trace_count, allocations, frees;
static bool overflow, watching;
void *__real_malloc(size_t);
void *__real_calloc(size_t,size_t);
void *__real_realloc(void*,size_t);
void __real_free(void*);
void *__wrap_malloc(size_t n) { if(watching) allocations++; return __real_malloc(n); }
void *__wrap_calloc(size_t n,size_t s) { if(watching) allocations++; return __real_calloc(n,s); }
void *__wrap_realloc(void *p,size_t n) { if(watching) allocations++; return __real_realloc(p,n); }
void __wrap_free(void *p) { if(watching) frees++; __real_free(p); }
bool vive_position_stamp(uint64_t value,uint64_t *result) {
  if(trace_count==32) overflow=true; else trace[trace_count++]=value;
  *result=value==8?10:value;
  return value!=7;
}
int main(int argc,char **argv) {
  if(argc!=2 || !argv[1][0] || argv[1][0]=='-') return 2;
  errno=0; char *end; unsigned long long selected=strtoull(argv[1],&end,10);
  if(errno || *end || selected>=sizeof(rows)/sizeof(rows[0])) return 2;
  const Row *row=&rows[selected];
  uint64_t bank[6]={7,9,UINT64_MAX,UINT64_MAX-1,101,102};
  uint64_t output[2]={UINT64_MAX,UINT64_MAX-1}, before[6];
  if(row->setup==@WIDE@) bank[0]=256;
  memcpy(before,bank,sizeof bank);
  const uint64_t *data=bank;
  size_t count=2, page=0;
  uint64_t *tag=&output[0], *payload=&output[1];
  uint8_t *region=NULL;
  switch(row->setup) {
    case @NULL_EMPTY@: data=NULL; count=0; break;
    case @UNALIGNED_EMPTY@: data=(const uint64_t *)((uintptr_t)bank+1); count=0; break;
    case @NULL_NONEMPTY@: data=NULL; count=1; break;
    case @UNALIGNED_NONEMPTY@: data=(const uint64_t *)((uintptr_t)bank+1); count=1; break;
    case @COUNT_OVERFLOW@: count=SIZE_MAX/sizeof(uint64_t)+1; break;
    case @ADDRESS_WRAP@: data=(const uint64_t *)(UINTPTR_MAX & ~(uintptr_t)7); count=2; break;
    case @NULL_TAG@: tag=NULL; break;
    case @NULL_PAYLOAD@: payload=NULL; break;
    case @TAG_INPUT_ALIAS@: tag=&bank[0]; break;
    case @PAYLOAD_INPUT_ALIAS@: payload=&bank[0]; break;
    case @OUTPUT_ALIAS@: payload=tag; break;
    case @ADJACENT_RESULT@: tag=&bank[2]; payload=&bank[3]; break;
    case @GUARD_LEFT@: case @GUARD_RIGHT@: {
      long n=sysconf(_SC_PAGESIZE);
      if(n<16 || (size_t)n%_Alignof(uint64_t)) return 3;
      page=(size_t)n;
      region=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
      if(region==MAP_FAILED || mprotect(region+page,page,PROT_READ|PROT_WRITE)) return 3;
      uint64_t *live=(uint64_t *)(region+(row->setup==@GUARD_LEFT@?page:2*page-16));
      live[0]=7; live[1]=9; data=live;
      if(mprotect(region+page,page,PROT_READ)) return 3;
      break;
    }
    case @ORDINARY@: case @WIDE@: break;
    default: return 2;
  }
  watching=true;
  bool ok;
  switch(row->program) {
@CALLS@
    default: return 2;
  }
  watching=false;
  if(overflow || allocations || frees) return 4;
  if(ok && (!tag || !payload)) return 5;
  for(size_t i=0;i<6;i++)
    if((!ok || (&bank[i]!=tag && &bank[i]!=payload)) && bank[i]!=before[i]) return 6;
  for(size_t i=0;i<2;i++)
    if((!ok || (&output[i]!=tag && &output[i]!=payload)) && output[i]!=UINT64_MAX-i) return 7;
  if(region && (data[0]!=7 || data[1]!=9)) return 8;
  printf("{\"id\":\"%s\",\"ok\":%s,\"words\":[",row->id,ok?"true":"false");
  if(ok) printf("%" PRIu64 ",%" PRIu64,*tag,*payload);
  printf("],\"trace\":[");
  for(size_t i=0;i<trace_count;i++) printf("%s%" PRIu64,i?",":"",trace[i]);
  printf("],\"allocations\":%zu,\"frees\":%zu,\"storage_preserved\":true}\n",allocations,frees);
  if(region && munmap(region,3*page)) return 3;
  return 0;
}
'''


def render_observer(plan):
    programs = {p['id']: (i, p) for i, p in enumerate(plan['programs'])}
    require(set(programs) == {'count', 'read', 'effects'}, 'host program set changed')
    inputs, calls = [], []
    for row in plan['cases']:
        require(re.fullmatch('[a-z0-9-]+', row['id']) and row['setup'] in SETUPS, 'invalid host row')
        require(type(row['scalar']) is int and 0 <= row['scalar'] < 2**64, 'invalid scalar input')
        inputs.append('  {'+json.dumps(row['id'])+','+str(programs[row['program']][0])+','+
                      str(SETUPS.index(row['setup']))+',UINT64_C('+str(row['scalar'])+')}')
    for index, program in programs.values():
        arguments = 'data,count,'+('row->scalar,' if program['input_kinds'] == ['span','word'] else '')+'tag,payload'
        calls.append('    case '+str(index)+': ok='+program['symbol']+'('+arguments+'); break;')
    text = OBSERVER.replace('@ROWS@', ',\n'.join(inputs)).replace('@CALLS@', '\n'.join(calls))
    for index, setup in enumerate(SETUPS):
        text = text.replace('@'+setup.upper().replace('-', '_')+'@', str(index))
    require('@' not in text, 'unexpanded host observer template')
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--correction-freeze', required=True)
    parser.add_argument('--core-review-freeze', help='explicit later review of incoming Core guard compatibility')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)
    runtime = import_module('surface.tests.libraries.word-spans.run_runtime')
    report = dict(status='running', commands=[], artifacts=[], observations=[],
                  core_admissions=0, provider_admissions=0, authority_refusals=0,
                  native_observations=0, reference_execution=False,
                  limits='Selected Linux x86_64 host probes and scripted native traces only. '
                         'No output-alignment/liveness validation, no-copy proof, performance or native theorem.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    dependencies = ['core', 'surface/compiler', 'surface/tools', 'surface/vive',
                    'surface/tests/cross_layer/processes.py']
    dependencies += [str((HERE/name).relative_to(ROOT)) for name in (
        'host-native.json', 'run_host.py', 'run_runtime.py', 'runtime-shapes.json',
        'source-cases.json', 'host-boundary.json', 'provider.vive', 'effects.json', 'effect-corrections.json',
        'host-core-review.json')]

    def unchanged():
        require(git('rev-parse', 'HEAD') == report['source_revision'], 'HEAD changed during host campaign')
        require(not git('status', '--porcelain', '--', *dependencies), 'guarded host dependency dirty')

    def run(label, argv, code=0, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS':'detect_leaks=1', 'UBSAN_OPTIONS':'halt_on_error=1'})
        except BaseException as error:
            report['commands'].append(dict(label=label, argv=list(map(norm, argv)),
                outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''),
                stderr=norm(getattr(error, 'stderr', '') or '')))
            save(); raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        require(result.returncode == code, label+': '+str(result.returncode)+' '+result.stderr[-2000:])
        require(not result.stderr if code == 0 else not result.stdout, label+': wrong output stream')
        return result.stdout if code == 0 else result.stderr

    save()
    try:
        report.update(source_revision=git('rev-parse', 'HEAD'), core_tools_built_from=git('rev-parse', args.core_tools_built_from),
                      host_freeze=git('rev-parse', HOST_FREEZE), correction_freeze=git('rev-parse', args.correction_freeze))
        unchanged()
        require(not git('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'),
                'Core differs from recorded tool build')
        plan = json.loads((HERE/'host-native.json').read_text())
        reviewed_core = plan['reviewed_core']
        if args.core_review_freeze:
            path = HERE/'host-core-review.json'
            freeze = git('rev-parse', args.core_review_freeze)
            require(subprocess.check_output(['git','show',freeze+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT)
                    == path.read_bytes(), 'changed explicit host Core review')
            review = json.loads(path.read_text())
            require(review['format']=='word-span-host-core-review-1' and
                    review['from']==git('rev-parse', reviewed_core), 'host review base changed')
            reviewed_core = git('rev-parse', review['reviewed_core'])
            same(git('diff','--name-only',review['from'],reviewed_core,'--','core/Vive','core/runtime').splitlines(),
                 review['changed_paths'], 'host review does not cover exact incoming Core delta')
            for guard in review['unchanged_guard_paths']:
                require(not git('diff',review['from'],reviewed_core,'--',guard), 'reviewed guard implementation changed')
            report.update(core_guard_review=review, core_guard_review_freeze=freeze)
        require(not git('diff', reviewed_core, report['source_revision'], '--', 'core/Vive', 'core/runtime'),
                'Core implementation differs from reviewed invalid-input guard contract')
        freezes = [(HOST_FREEZE, ['host-native.json']), (plan['freezes']['host'], ['host-boundary.json','provider.vive']),
                   (plan['freezes']['source'], ['source-cases.json']), (plan['freezes']['effects'], ['effects.json']),
                   (plan['freezes']['shapes'], ['runtime-shapes.json']), (args.correction_freeze, ['effect-corrections.json'])]
        report['frozen_inputs'] = []
        for freeze, names in freezes:
            revision = git('rev-parse', freeze)
            for name in names:
                path = HERE/name
                relative = path.relative_to(ROOT).as_posix()
                require(subprocess.check_output(['git','show',revision+':'+relative],cwd=ROOT)
                        == path.read_bytes(), 'changed host dependency freeze: '+name)
                report['frozen_inputs'].append(dict(path=relative, revision=revision))
        contract = json.loads((HERE/'source-cases.json').read_text())
        old = json.loads((HERE/'host-boundary.json').read_text())
        require(len({r['id'] for r in plan['cases']}) == len(plan['cases']) == 30, 'host row count/identity changed')
        same(sorted({r['original'] for r in plan['cases'] if 'original' in r}),
             sorted(r['id'] for r in old['checked_cases']), 'original host coverage incomplete')
        effects = runtime.load_effects()
        report['effect_correction'] = json.loads((HERE/'effect-corrections.json').read_text())
        clang = run('clang-version', ['clang-18','--version'])
        require(re.search(r'\bclang version 18\.', clang), 'host campaign requires Clang18')
        run('lean-version', [lake,'env','lean','--version'], cwd=CORE)
        providers = {'ordinary': HERE/'provider.vive', 'effects': out/'effects-provider.vive'}
        providers['effects'].write_text(effects['native_provider'])
        for name, provider in providers.items():
            run(name+'-provider-admit',[CORE/'.lake/build/bin/vive','check',provider]); report['provider_admissions'] += 1
        expected_header, observer = header(plan), render_observer(plan)
        report['host_header'], report['host_observer'] = expected_header, observer
        for strategy in ('inline','shared'):
            directory = out/strategy; directory.mkdir()
            (directory/'expected.h').write_text(expected_header)
            host = directory/'host.c'; host.write_text(observer)
            generated_paths = []
            for shape in plan['programs']:
                label = strategy+'-'+shape['id']; folder = directory/shape['id']; folder.mkdir()
                case = next(c for c in (effects if shape['id']=='effects' else contract)['cases'] if c['id']==shape['case'])
                files = {'source.vive':case['source']} if shape['id']=='effects' else case['files']
                for name, text in files.items():
                    path = folder/name; require(path.resolve().is_relative_to(folder), 'Source path escape')
                    path.parent.mkdir(parents=True,exist_ok=True); path.write_text(text)
                source, core, mapping = folder/'source.vive', folder/'program.vive', folder/'program.map.json'
                provider = providers['effects' if shape['id']=='effects' else 'ordinary']
                options = ['--core-library',provider,'--core-query','compiled','--lake',lake]
                api = json.loads(run(label+'-api',[sys.executable,ROOT/'surface/vive','api',source,'--entry','run',*options]))
                runtime.check_api(api, {**shape,'entry':'run','expected_profile':'scalar-0-readonly-words'})
                run(label+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,'--entry','run',
                    '--calls',strategy,'--output',core,'--map',mapping,*options])
                run(label+'-Core',[CORE/'.lake/build/bin/vive','check',core]); report['core_admissions'] += 1
                declaration = json.loads(run(label+'-declarations',[CORE/'.lake/build/bin/declarations',core]))
                runtime.check_declaration(declaration, shape, plan['shape'])
                command = [CORE/'.lake/build/bin/nativeC','export',core,'surface_export',shape['symbol']]
                if shape['id']=='effects':
                    for name, grant in (('none', []), ('wrong', ['--trust-foreign-module',core])):
                        error = run(label+'-'+name+'-grant',command+grant,code=1)
                        require('requires host trust' in error,'wrong foreign authority refusal'); report['authority_refusals'] += 1
                    command += ['--trust-foreign-module',provider]
                generated = run(label+'-export',command)
                guard = reviewed_wrapper(generated, shape['symbol'])
                path = folder/'generated.c'; path.write_text(generated); generated_paths.append(path)
                report['artifacts'].append(dict(subject=label, api=api, core=core.read_text(),
                    mapping=json.loads(mapping.read_text()), declarations=declaration, generated=generated, reviewed_guard=guard))
            for mode, flags in runtime.MODES.items():
                binary = directory/(mode+'.bin')
                # Each generated source is a separate translation unit. The
                # forced header checks its definition against authored types.
                run(strategy+'-'+mode+'-build',['clang-18','-std=c11','-D_GNU_SOURCE',*flags,'-Werror',
                    '-I',CORE/'runtime','-I',directory,'-include',directory/'expected.h',
                    *generated_paths,host,'-Wl,--wrap=malloc','-Wl,--wrap=calloc',
                    '-Wl,--wrap=realloc','-Wl,--wrap=free','-o',binary])
                for index, row in enumerate(plan['cases']):
                    answer = json.loads(run(strategy+'-'+mode+'-'+row['id'],[binary,index]))
                    expected = {key:row[key] for key in ('id','ok','words','trace')}
                    expected.update(allocations=0,frees=0,storage_preserved=True)
                    same(answer,expected,'host value/trace/publication mismatch: '+row['id'])
                    report['observations'].append(dict(strategy=strategy,mode=mode,case=row['id'],actual=answer,expected=expected))
                    report['native_observations'] += 1
                unchanged(); save()
        require(report['native_observations']==180 and report['core_admissions']==6 and
                report['provider_admissions']==2 and report['authority_refusals']==4, 'host campaign coverage changed')
        unchanged(); report['status']='passed-bounded-native-host'; save()
        print('PASS:180 native host observations;12 original groups;4 foreign grant refusals;no Reference execution')
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error)); save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            raise
        print('FAIL:',error,file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
