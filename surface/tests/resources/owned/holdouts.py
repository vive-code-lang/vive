#!/usr/bin/env python3
"""Later owner/domain/trap holdouts; independent of the frozen acceptance corpus."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from replay import HERE, ROOT, CORE, Checked, CoreLibrary, query, Emitter, emit_shared
from replay import inputs, controls, reference_expected, model_source, PROVIDER


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--mapping',action='store_true',help='run the later mixed owner/scalar mapping cases')
    args = parser.parse_args()
    compilers = {name:shutil.which(name) for name in ('clang','gcc')}
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    env = {**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    out = args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    checker, native = (CORE/'.lake/build/bin'/n for n in ('vive','nativeC'))
    report = dict(status='running',later_holdouts=True,mapping=args.mapping,reference=[],native=[],controls=[])
    def save():
        args.report.write_text(json.dumps(report,indent=2)+'\n')
    def run(label,argv,reject=False):
        p = subprocess.run(list(map(str,argv)),cwd=CORE,env=env,capture_output=True,text=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if reject: assert p.returncode,(label,'accepted')
        elif p.returncode: raise RuntimeError(f'{label}: {p.stderr[-1600:]}')
        return p
    def generate(source,library,directory,strategy):
        checked = Checked(source,CoreLibrary(library,query(library,lake=lake),directory))
        text,_ = emit_shared(checked,'run') if strategy=='shared' else Emitter(checked).program_export('run')
        path=directory/(strategy+'.vive');path.write_text(text);return path
    base = (HERE/'program.vive').read_text()
    wrapper = (HERE/'library.vive').read_text()
    argument_wrapper = '''
proc close_with in owner:ExitResource mode:word data?:word ok mode data err mode data
  call close_owner owner data -> good bad
good:
  return ok
bad:
  return err
end
'''
    sources = {
        'narrow':base.replace('Value = 0..63','Value = 0..7').replace('Code = 0..63','Code = 0..7'),
        'helper':base.replace('Small(value)','tighten(value)').replace('Small(v)','tighten(v)') +
                 '\ntighten(n:Value)->Small { return Small(n); }\n',
        'argument':base.replace('sum Report','close_with(take owner:ExitResource,mode:Small)->Result[Done,Code];\nsum Report').replace('match close_owner(h)','match close_with(h,Small(value))'),
        'mapping':(HERE/'mapping.vive').read_text()}
    save()
    try:
        report['git_base']=run('git',['git','rev-parse','HEAD']).stdout.strip()
        cases=json.loads((HERE/('mapping-cases.json' if args.mapping else 'holdouts.json')).read_text())['cases']
        for case in cases:
            directory=out/case['id'];directory.mkdir()
            (directory/'provider.vive').write_text(model_source(case))
            extra = argument_wrapper if case['profile']=='argument' else ''
            if case['profile']=='mapping': extra = (HERE/'mapping-library.vive').read_text()
            model_library=directory/'model-library.vive'
            model_library.write_text(wrapper.replace('../exit-policy-foreign.vive','provider.vive')+extra)
            native_library=directory/'native-library.vive'
            native_library.write_text(wrapper.replace('../exit-policy-foreign.vive',os.path.relpath(PROVIDER,directory))+extra)
            for strategy in ('inline','shared'):
                label=case['id']+'-'+strategy
                source=sources[case['profile']]
                path=generate(source,model_library,directory,strategy)
                observed=json.loads(run(label+'-ref',[lake,'env','lean','--run',HERE.parents[1]/'results/Reference.lean',
                    path,'surface_export',','.join(map(str,inputs(case)))]).stdout)
                assert observed==reference_expected(case),(label,observed)
                report['reference'].append(dict(id=case['id'],strategy=strategy,observed=observed))
                path=generate(source,native_library,directory,strategy)
                c=directory/(strategy+'.c')
                c.write_text(run(label+'-emit',[native,'export',path,'surface_export','vive_exit_policy',
                    '--trust-foreign-module',PROVIDER]).stdout)
                for compiler, cc in compilers.items():
                    for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                        name=label+'-'+compiler+'-'+profile;binary=out/name
                        run(name+'-compile',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,HERE.parent/'exit-policy-adapter.c','-o',binary])
                        observed=json.loads(run(name,[binary,*inputs(case),*controls(case)]).stdout)
                        assert observed==case['expected'],(name,observed,case['expected'])
                        report['native'].append(dict(id=case['id'],strategy=strategy,compiler=compiler,profile=profile,observed=observed))
                save()
        if args.mapping:
            case = next(c for c in cases if c['id']=='mapping-23')
            original_path = out/'mapping-23/inline.vive'
            text = original_path.read_text()
            changed, count = re.subn(r'call settle (\w+) (\w+) (\w+) (\w+) ->',
                                    r'call settle \3 \2 \1 \4 ->', text)
            assert count == 1
            path = original_path.with_name('reversed.vive'); path.write_text(changed)
            c = path.with_suffix('.c')
            c.write_text(run('mapping-reversed-emit',[native,'export',path,'surface_export','vive_exit_policy',
                '--trust-foreign-module',PROVIDER]).stdout)
            binary = path.with_suffix('.bin')
            run('mapping-reversed-compile',[compilers['clang'],'-O2','-I',CORE/'runtime',c,
                HERE.parent/'exit-policy-adapter.c','-o',binary])
            observed = json.loads(run('mapping-reversed',[binary,*inputs(case),*controls(case)]).stdout)
            assert observed != case['expected'], 'reversed scalar mapping mutation survived'
            report['controls'].append(dict(id='reversed-scalar-mapping',admitted=True,detected=True,observed=observed))
        original_cases=json.loads((HERE.parent/'exit-policy.json').read_text())['cases']
        mutations=[('swap-errors',base.replace('Both(e,c)','Both(c,e)'),'early-two-errors'),
                   ('publish-after-close-error',base.replace('Cleanup(c)','Ok(Value(c))'),'early-value-close-zero-error'),
                   ('weaken-guard',base.replace('Small = 0..3','Small = 0..63'),'trap-after-read')]
        for label,source,case_id in mutations:
            directory=out/label;directory.mkdir();case=next(c for c in original_cases if c['id']==case_id)
            path=generate(source,HERE/'library.vive',directory,'inline')
            c=directory/'mutant.c';c.write_text(run(label+'-emit',[native,'export',path,'surface_export','vive_exit_policy',
                '--trust-foreign-module',PROVIDER]).stdout)
            binary=directory/'mutant'
            run(label+'-compile',[compilers['clang'],'-O2','-I',CORE/'runtime',c,HERE.parent/'exit-policy-adapter.c','-o',binary])
            observed=json.loads(run(label,[binary,*inputs(case),*controls(case)]).stdout)
            assert observed!=case['expected'],(label,'mutation survived')
            report['controls'].append(dict(id=label,admitted=True,detected=True,observed=observed))
        directory=out/'skip-finalization';directory.mkdir()
        path=generate(base,HERE/'library.vive',directory,'inline');original=path.read_text()
        calls=list(re.finditer(r'call close_owner \w+ \w+ -> \w+ \w+',original))
        assert len(calls)==2
        for index,match in enumerate(calls):
            mutant=directory/f'skip-{index}.vive'
            mutant.write_text(original[:match.start()]+'jump b1'+original[match.end():])
            rejected=run(f'skip-{index}',[checker,'check',mutant],True)
            assert any(message in rejected.stderr for message in ('must be vacant', 'different ownership states')),rejected.stderr
            report['controls'].append(dict(id=f'skip-finalizer-{index}',core_rejected=True))
        report.update(status='passed',passed=True);save()
        print(f'PASS: {len(report["reference"])} reference, {len(report["native"])} native, {len(report["controls"])} controls')
        return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
