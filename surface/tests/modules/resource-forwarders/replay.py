#!/usr/bin/env python3
"""Qualify resource forwarding against frozen physical-owner expectations."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
NESTED = ROOT/'surface/tests/resources/nested'
LIBRARY = NESTED/'library.vive'
sys.path[:0] = [str(ROOT), str(NESTED)]
from surface.tests.resource_forwarding_fixtures import CORPUS, cases_for, fixture, inputs_for, refuse

spec = importlib.util.spec_from_file_location('nested_owner_control', NESTED/'replay.py')
control = importlib.util.module_from_spec(spec); spec.loader.exec_module(control)

# This adapter changes only the C call arity; the original physical observer and
# all expected values remain untouched. It never sees provider controls/oracles.
ADAPTER = '''#include <stdbool.h>
#include <stdint.h>
extern bool vive_bound(uint64_t,uint64_t*,uint64_t*,uint64_t*,uint64_t*);
bool vive_nested(uint64_t flow,uint64_t value,uint64_t*a,uint64_t*b,uint64_t*c,uint64_t*d) {
  (void)flow; return vive_bound(value,a,b,c,d);
}
'''


def wrong_owner(source):
    # Shared emission gives helpers their own slots. Mutate only the procedure
    # that owns both acquisitions, never a same-spelled slot in another body.
    bodies = [m for m in re.finditer(r'(?ms)^proc .*?^end$', source)
              if re.search(r'\bcall open_inner ', m[0])]
    assert len(bodies)==1, 'expected one acquiring procedure'
    body = bodies[0]
    return source[:body.start()]+control.wrong_owner(body[0])+source[body.end():]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lake', 'cc', 'core-tools-built-from'): parser.add_argument('--'+name, required=True)
    for name in ('artifacts', 'report'): parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute(); cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report = dict(status='running', freeze_commit='96e6bbd1',
        core_tools_built_from=args.core_tools_built_from, reference={}, native={},
        rejections=[], grants=[], controls=[], commands=[])
    adapter = out/'bound-adapter.c'; adapter.write_text(ADAPTER)

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(args.report)

    def run(label, argv, code=0):
        argv = list(map(str, argv))
        result = subprocess.run(argv, cwd=CORE, env=env, text=True, capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=argv, exit_code=result.returncode,
            stdout_bytes=len(result.stdout.encode()), stderr_bytes=len(result.stderr.encode())))
        if '-sanitized-' in label and not label.endswith(('-cc', '-export')) and result.stderr:
            raise RuntimeError(label+': sanitizer diagnostic: '+result.stderr[-1800:])
        if result.returncode != code:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1800:]}')
        return result

    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'], cwd=ROOT).returncode == 0
        return {name:subprocess.check_output(['git','rev-parse',ref], cwd=ROOT, text=True).strip()
                for name,ref in (('commit','HEAD'),('tree','HEAD^{tree}'))}

    def emit(label, source, entry, strategy, library=LIBRARY, directory=out):
        path = directory/(label+'.vive')
        run(label+'-emit', [ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
            '--calls',strategy,'--core-library',library,'--lake',lake,'--output',path])
        run(label+'-check', [CORE/'.lake/build/bin/vive','check',path])
        return path

    def native(label, path, entry, flags):
        bound = CORPUS['entries'][entry] is not None
        source = out/(label+'.c'); binary = out/(label+'.bin')
        source.write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC','export',
            path,'surface_export','vive_bound' if bound else 'vive_nested',
            '--trust-foreign-module',LIBRARY]).stdout)
        run(label+'-cc', [cc,'-std=c11',*flags,'-I',CORE/'runtime',source,
            NESTED/'observer.c',*([adapter] if bound else []),'-o',binary])
        return binary

    def reference(label, path, entry, case):
        inputs = inputs_for(entry, case)
        return json.loads(run(label, [lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
            path,'surface_export',','.join(map(str,inputs)) or '-']).stdout)

    def wanted_reference(entry, case):
        return {**control.expected_reference(case), 'inputs':inputs_for(entry, case)}

    save()
    try:
        report['source_state_start'] = state()
        report['compiler'] = run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        roots = {variant:fixture(out/variant,variant) for variant in CORPUS['roots']}
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            entry = refuse(out/case['id'],case)
            result = run(case['id'], [ROOT/'surface/vive','check',entry,
                '--core-library',LIBRARY,'--lake',lake],2)
            diagnostic = json.loads(result.stderr)['diagnostic']
            assert not result.stdout and diagnostic['code']==case['diagnostic']
            assert diagnostic['source']==case['target']
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        missing = run('missing-library',[ROOT/'surface/vive','check',roots['alias']],2)
        report['missing_library'] = json.loads(missing.stderr)['diagnostic']
        assert not missing.stdout and report['missing_library']['code']=='S_UNSUPPORTED'
        for variant, source in roots.items():
            for entry in CORPUS['entries']:
                cases = cases_for(entry)
                for strategy in ('inline','shared'):
                    label = f'{variant}-{entry}-{strategy}'
                    path = emit(label,source,entry,strategy)
                    for grant in (None,source):
                        name = label+('-ungranted' if grant is None else '-wrong-grant')
                        command = [CORE/'.lake/build/bin/nativeC','export',path,'surface_export','untrusted']
                        if grant: command += ['--trust-foreign-module',grant]
                        denied = run(name,command,1)
                        assert not denied.stdout and 'requires host trust' in denied.stderr
                        report['grants'].append(dict(id=name,stdout_empty=True))
                    rows = []
                    for case in cases:
                        name = label+'-'+case['id']; directory = out/name; directory.mkdir()
                        provider = directory/'library.vive'; provider.write_text(control.model_source(case['provider']))
                        modeled = emit(name,source,entry,strategy,provider,directory)
                        observed = reference(name+'-reference',modeled,entry,case)
                        assert observed==wanted_reference(entry,case),(name,observed)
                        rows.append(dict(id=case['id'],observed=observed))
                    report['reference'][label] = rows; save()
                    for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                            'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                        name = label+'-'+profile; binary = native(name,path,entry,flags); rows=[]
                        for case in cases:
                            observed = json.loads(run(name+'-'+case['id'],
                                [binary,*control.provider_arguments(case)]).stdout)
                            assert observed==case['expected'],(name,case['id'],observed)
                            rows.append(dict(id=case['id'],observed=observed))
                        report['native'][name] = rows; save()
                    print(label, 'passed', len(cases), 'Reference +', len(cases)*3, 'native', flush=True)

        holdout = next(c for c in cases_for('ordinary') if c['id']=='ordinary-value-five')
        trap = next(c for c in cases_for('inspected') if c['id']=='trap-flow-3')
        for strategy in ('inline','shared'):
            label = 'wrong-bound-'+strategy
            source = fixture(out/label)
            text = source.read_text(); old = 'pub ordinary = w.run(flow:0);'
            assert text.count(old)==1
            source.write_text(text.replace(old,'pub ordinary = w.run(flow:3);'))
            path = emit(label,source,'ordinary',strategy)
            binary = native(label,path,'ordinary',['-O2'])
            observed = json.loads(run(label+'-observe',[binary,*control.provider_arguments(holdout)]).stdout)
            assert observed==trap['expected'] and observed!=holdout['expected']
            provider = source.parent/'library.vive'; provider.write_text(control.model_source(holdout['provider']))
            model = emit(label+'-model',source,'ordinary',strategy,provider)
            ref = reference(label+'-reference',model,'ordinary',holdout)
            assert ref==wanted_reference('ordinary',trap) and ref!=wanted_reference('ordinary',holdout)
            report['controls'].append(dict(id=label,admitted=True,detected=True,native=observed,reference=ref))

            label = 'wrong-owner-'+strategy
            original = out/f'alias-run-{strategy}.vive'; mutant = out/(label+'.vive')
            mutant.write_text(wrong_owner(original.read_text()))
            run(label+'-check',[CORE/'.lake/build/bin/vive','check',mutant])
            binary = native(label,mutant,'run',['-O2'])
            case = next(c for c in cases_for('run') if c['id']=='ordinary-0-distinct')
            observed = json.loads(run(label+'-observe',[binary,*control.provider_arguments(case)]).stdout)
            assert observed['words']==[0,9,0,0] and observed['events'][2]=='read:inner:ok:9'
            assert observed['finalizations']==[1,1] and observed['live']==[False,False]
            original = out/f'alias-run-{strategy}-ordinary-0-distinct'/f'alias-run-{strategy}-ordinary-0-distinct.vive'
            modeled = original.parent/(label+'.vive'); modeled.write_text(wrong_owner(original.read_text()))
            run(label+'-model-check',[CORE/'.lake/build/bin/vive','check',modeled])
            ref = reference(label+'-reference',modeled,'run',case)
            assert ref==dict(inputs=case['inputs'],ok=True,words=[0,9,0,0],fault=None)
            report['controls'].append(dict(id=label,admitted=True,detected=True,native=observed,reference=ref))
        report['source_state_end'] = state()
        assert report['source_state_start']==report['source_state_end']
        report.update(status='passed',reference_count=sum(map(len,report['reference'].values())),
            native_count=sum(map(len,report['native'].values())),
            limits=['Closed public values with private unborrowed resources only; existing acquisition/custody/grant limits remain.',
                    'Finite provider Reference checks and separate real-file observations; no native correctness proof.',
                    'No public owners, imported transitions, multiple providers, arbitrary foreign traps or cancellation.',
                    'No whole-agent token or binary-size claim.'])
        save(); print('PASS:',report['reference_count'],'Reference /',report['native_count'],'native')
    except Exception as error:
        report.update(status='failed',error=str(error)); save(); raise


if __name__ == '__main__': main()
