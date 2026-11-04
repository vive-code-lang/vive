#!/usr/bin/env python3
"""Run frozen helper-window values/traces through Source,Core and native C."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT/'core'
SYNTAX = HERE.parent/'syntax'
MODES = {'O0':['-O0'], 'O2':['-O2'], 'sanitized':[
    '-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}


def require(condition, message):
    if not condition: raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv): return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    revision, build = git('rev-parse','HEAD'), git('rev-parse',args.core_tools_built_from)
    guarded = ['core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT)),
               str((SYNTAX/'position_observer.c').relative_to(ROOT)),
               str((HERE.parent/'av1/Reference.lean').relative_to(ROOT))]
    report = dict(status='running', source_revision=revision, core_tools_built_from=build,
        commands=[], artifacts=[], reference=[], native=[], provider_admissions=0,
        core_admissions=0, authority_refusals=0, reference_observations=0, native_observations=0,
        manual_reference_observations=0, manual_native_observations=0, null_observations=0,
        limits='Finite Source/helper and separately authored Core controls with scripted synchronous effects;'
               'no native theorem,general borrows/resources,performance or token-efficiency claim.')

    def norm(value): return str(value).replace(str(out),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        path=out/'report.tmp';path.write_text(norm(json.dumps(report,indent=2))+'\n');path.replace(out/'report.json')
    def unchanged():
        require(git('rev-parse','HEAD')==revision,'HEAD changed during replay')
        require(not git('status','--porcelain','--',*guarded),'guarded sources changed')
    def run(label, argv, *, code=0, cwd=ROOT):
        try:
            result=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label,outcome='timeout'));save();raise
        report['commands'].append(dict(label=label,argv=list(map(norm,argv)),returncode=result.returncode,
                                       stdout=norm(result.stdout),stderr=norm(result.stderr)))
        save();require(result.returncode==code,label+': '+result.stderr[-2200:])
        return result.stdout if code==0 else result.stderr

    def reference(label, program, entry, rows, directory, manual=False):
        cases=[dict(bytes=list(bytes.fromhex(r['hex'])),inputs=r['inputs'],ok=r['ok'],words=r['words']) for r in rows]
        path=directory/(label+'-inputs.json');path.write_text(json.dumps(cases)+'\n')
        answer=json.loads(run(label+'-reference',[lake,'env','lean','--run',HERE.parent/'av1/Reference.lean',
            program,entry,path],cwd=CORE))
        expected=dict(cases=len(rows),accepted=sum(r['ok'] for r in rows),refused=sum(not r['ok'] for r in rows),
                      unchanged_memory=len(rows),allocations=0)
        require(answer==expected,label+': reference mismatch '+str(answer))
        report['reference'].append(dict(subject=label,manual=manual,cases=cases,observed=answer))
        report['manual_reference_observations' if manual else 'reference_observations']+=len(rows)

    def native(label, program, entry, rows, directory, inputs, outputs, grant=None, manual=False, nullable=False):
        command=[CORE/'.lake/build/bin/nativeC','export',program,entry,'vive_helper_entry']
        if grant:
            for kind, selected in [('none',None),('wrong',program)]:
                denied=command+(['--trust-foreign-module',selected] if selected else [])
                error=run(label+'-'+kind+'-grant',denied,code=1)
                require('requires host trust' in error,'unexpected authority refusal')
                report['authority_refusals']+=1
            command+=['--trust-foreign-module',grant]
        generated=run(label+'-export',command)
        require(inputs in range(4) and outputs in (1,2),'unsupported fixture ABI')
        scalar=['first','last','mode'][:inputs]
        parameters='const uint8_t *data,size_t length,uint64_t first,uint64_t last,uint64_t mode,uint64_t *out0'
        if outputs==2: parameters+=',uint64_t *out1'
        actuals=['data','length',*scalar,'out0',*(['out1'] if outputs==2 else [])]
        adapter='\nbool vive_position('+parameters+') { return vive_helper_entry('+','.join(actuals)+'); }\n'
        observer='#include "'+str(SYNTAX/'position_observer.c')+'"\n'
        if nullable:
            observer='#define main guarded_position_main\n'+observer+'#undef main\n'
            observer+='''int main(int argc,char **argv) {
  if (argc==2 && !strcmp(argv[1],"--null-empty")) {
    uint64_t a=UINT64_MAX,b=UINT64_MAX-1;
    bool ok=vive_position(NULL,0,0,0,0,&a,&b);
    if (!ok && (a!=UINT64_MAX || b!=UINT64_MAX-1)) return 4;
    printf("{\\"ok\\":%s,\\"words\\":[",ok?"true":"false");
    if (ok) printf("%" PRIu64 ",%" PRIu64,a,b);
    puts("],\\"trace\\":[]}");return 0;
  }
  return guarded_position_main(argc,argv);
}
'''
        source=directory/'generated.c';source.write_text('#define _GNU_SOURCE\n'+generated+adapter+observer)
        for mode,flags in MODES.items():
            binary=directory/(mode+'.bin')
            run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,
                '-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
                '-DOUTPUT_WORDS='+str(outputs),'-I',CORE/'runtime',source,'-o',binary])
            for placement in ('left','right'):
                for row in rows:
                    scalars=[*row['inputs'],*([0]*(3-len(row['inputs'])))]
                    answer=json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'],
                        [binary,row['hex'],*scalars,placement]))
                    expected=dict(ok=row['ok'],words=row['words'],trace=row.get('trace',[]))
                    require(answer==expected,label+': native mismatch '+str((row['id'],answer,expected)))
                    report['native'].append(dict(subject=label,mode=mode,placement=placement,case=row['id'],
                                                 manual=manual,observed=answer))
                    report['manual_native_observations' if manual else 'native_observations']+=1
            if nullable:
                answer=json.loads(run(label+'-'+mode+'-null',[binary,'--null-empty']))
                require(answer==dict(ok=True,words=[1,0],trace=[]),'null empty result mismatch')
                report['null_observations']+=1
            save();unchanged()

    save()
    try:
        unchanged();require(not git('diff',build,revision,'--','core'),'Core differs from actual build')
        freezes={'77a1a8cae':['cases.json','ordering.json','provider.vive'],
                 'ff302f42d':['additions.json'],'71cc55a83':['runtime-controls.json'],
                 '73b918546':['manual.vive','manual-corrections.json']}
        for freeze,names in freezes.items():
            for name in names:
                path=HERE/name
                frozen=subprocess.check_output(['git','show',freeze+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT)
                require(frozen==path.read_bytes(),'changed frozen input '+name)
        report['freezes']=freezes
        values=json.loads((HERE/'cases.json').read_text());ordering=json.loads((HERE/'ordering.json').read_text())
        additions=json.loads((HERE/'additions.json').read_text());controls=json.loads((HERE/'runtime-controls.json').read_text())
        providers={'values':HERE/'provider.vive'}
        for kind in ('native','reference'):
            path=out/(kind+'-provider.vive');path.write_text(ordering[kind+'_provider']);providers[kind]=path
        for kind,path in providers.items():
            run(kind+'-provider-check',[CORE/'.lake/build/bin/vive','check',path]);report['provider_admissions']+=1
        jobs=[(c,'values') for c in values['cases'] if c['candidate']['status']=='checked']
        jobs += [(c,'ordering') for c in ordering['cases']]
        jobs += [(c,c['provider']) for c in additions['cases'] if c['candidate']['status']=='checked']
        jobs += [(dict(id='null-empty',source=controls['null_empty']['source'],observations=controls['null_empty']['observations']),'values')]
        for case,kind in jobs:
            match=re.search(r'pub\s+run\(([^)]*)\)->(\w+)',case['source'])
            require(match is not None,'unrecognized fixture root signature')
            count=len(match[1].split(','))-1;outputs=1 if match[2]=='Bool' else 2
            rows=case['observations'];require(all(len(r['inputs'])==count for r in rows),'fixture input arity changed')
            for strategy in ('inline','shared'):
                label=case['id']+'-'+strategy;directory=out/label;directory.mkdir()
                source=directory/'source.vive';source.write_text(case['source'])
                programs={}
                for receiver in ('reference','native'):
                    provider=providers['values' if kind=='values' else receiver]
                    program=directory/(receiver+'.vive');mapping=directory/(receiver+'.map.json')
                    run(label+'-'+receiver+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,
                        '--entry','run','--calls',strategy,'--core-library',provider,'--core-query','compiled',
                        '--lake',lake,'--output',program,'--map',mapping])
                    run(label+'-'+receiver+'-check',[CORE/'.lake/build/bin/vive','check',program]);report['core_admissions']+=1
                    programs[receiver]=program
                report['artifacts'].append(dict(subject=label,source=case['source'],
                    core_reference=norm(programs['reference'].read_text()),core_native=norm(programs['native'].read_text())))
                reference(label,programs['reference'],'surface_export',rows,directory)
                native(label,programs['native'],'surface_export',rows,directory,count,outputs,
                       grant=providers['native'] if kind=='ordering' else None,nullable=case['id']=='null-empty')
                save();unchanged()
        manual=HERE/'manual.vive';run('manual-check',[CORE/'.lake/build/bin/vive','check',manual]);report['core_admissions']+=1
        for entry in sorted({r['entry'] for r in controls['manual_cases']}):
            rows=[r for r in controls['manual_cases'] if r['entry']==entry]
            directory=out/entry;directory.mkdir()
            reference(entry,manual,entry,rows,directory,manual=True)
            native(entry,manual,entry,rows,directory,3,2,manual=True)
        report['status']='passed';unchanged();save()
        print('PASS:',report['reference_observations'],'Source Reference/',report['native_observations'],
              'native observations;',report['manual_reference_observations'],'manual Reference/',
              report['manual_native_observations'],'native;',report['null_observations'],'null observations')
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error,file=sys.stderr);return 1
    return 0


if __name__=='__main__': raise SystemExit(main())
