#!/usr/bin/env python3
"""Actual Surface -> checked Core -> reference/native owner-policy replay."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path[:0] = [str(ROOT), str(HERE.parent)]
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared
from surface.compiler.core_interface import query
from surface.compiler.core_calls import CoreLibrary
from exit_policy_model import source as model_source
from exit_policy_replay import inputs, controls, reference_expected, PROVIDER


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--binding', choices=('wrapper', 'direct'), default='wrapper')
    parser.add_argument('--outcome-helpers', action='store_true')
    parser.add_argument('--owner-helpers', action='store_true')
    parser.add_argument('--owner-helper-propagation', action='store_true')
    args = parser.parse_args()
    if args.outcome_helpers and args.binding != 'direct':
        parser.error('--outcome-helpers requires --binding direct')
    if args.owner_helpers and (args.binding != 'direct' or args.outcome_helpers):
        parser.error('--owner-helpers requires direct binding without --outcome-helpers')
    if args.owner_helper_propagation and not args.owner_helpers:
        parser.error('--owner-helper-propagation requires --owner-helpers')
    # Resolve the C compiler before adding Lake's bundled tools to PATH.
    cc = shutil.which(args.cc)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    env = {**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ.get('PATH', '')}
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    checker, native = (CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC'))
    report = dict(status='running', generated_from_surface=True,
                  oracle_freeze_commit='ee586cc', source_freeze_commit='e8a06d8',
                  reference=[], native={}, rejections=[], controls=[])
    report['binding'] = args.binding
    if args.binding == 'direct': report['direct_binding_freeze_commit'] = '40c83ca'
    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        tmp = args.report.with_suffix('.tmp')
        tmp.write_text(json.dumps(report, indent=2)+'\n'); tmp.replace(args.report)
    def run(label, argv, reject=False):
        p = subprocess.run(list(map(str, argv)), cwd=CORE, env=env,
                           text=True, capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout)
        (out/(label+'.stderr')).write_text(p.stderr)
        if reject:
            assert p.returncode, (label, 'unexpected acceptance')
        elif p.returncode:
            raise RuntimeError(f'{label}: {p.stderr[-1600:]}')
        return p
    def generate(source, library, directory, strategy):
        checked = Checked(source, CoreLibrary(library, query(library, lake=lake), directory))
        text, _ = emit_shared(checked, 'run') if strategy == 'shared' else Emitter(checked).program_export('run')
        path = directory / (strategy+'.vive'); path.write_text(text)
        return path
    save()
    try:
        report.update(git_base=run('git', ['git','rev-parse','HEAD']).stdout.strip(),
                      compiler=run('compiler', [cc,'--version']).stdout.splitlines()[0],
                      lake=run('lake', [lake,'--version']).stdout.strip())
        source = (HERE/('direct.vive' if args.binding == 'direct' else 'program.vive')).read_text()
        if args.outcome_helpers:
            source = (HERE.parents[1]/'parameters/owned.vive').read_text()
            report['source_variant'] = 'later-private-outcome-helpers'
            report.pop('source_freeze_commit')
            report.pop('direct_binding_freeze_commit', None)
        if args.owner_helpers:
            source = (HERE.parent/'helpers/program.vive').read_text()
            report['source_variant'] = 'private-retained-owner-helpers'
            report['source_freeze_commit'] = '66c4d35'
            report['diagnostic_correction_commit'] = '1cc0ba9'
            report.pop('direct_binding_freeze_commit', None)
        if args.owner_helper_propagation:
            original = '''inspect(edit h:ExitResource) -> Result[Value,Code] {
  work := read_resource(h);
  checked := checked_work(work);
  return work;
}
relay(edit h:ExitResource) -> Result[Value,Code] {
  return inspect(h);
}'''
            replacement = '''inspect(seed:Result[Value,Code], edit h:ExitResource) -> Result[Value,Code] {
  match seed {
    Ok(v) => { checked := Small(v+1); }
    Err(e) => { checked := Small(e-3); }
  }
  value := read_resource(h)?;
  checked := Small(value);
  return Ok(value);
}
relay(edit h:ExitResource, seed:Result[Value,Code]) -> Result[Value,Code] {
  return inspect(seed,h);
}'''
            assert source.count(original) == 1
            source = source.replace(original, replacement).replace('work = relay(h);','work = relay(h,Err(3));')
            (out/'later-owner-helper.surface.vive').write_text(source)
            report['source_variant'] = 'later-private-owner-helper-propagation'
            report['postimplementation_variant'] = True
        cases = json.loads((HERE.parent/'exit-policy.json').read_text())['cases']
        wrapper = (HERE/'library.vive').read_text()
        library = PROVIDER if args.binding == 'direct' else HERE/'library.vive'
        for strategy in ('inline','shared'):
            path = generate(source, library, out, strategy)
            run(strategy+'-check', [checker,'check',path])
            for grant in (None, path):
                label = strategy+('-no-grant' if grant is None else '-wrong-grant')
                argv = [native,'export',path,'surface_export','vive_exit_policy']
                if grant: argv += ['--trust-foreign-module',grant]
                refusal = run(label, argv, True)
                assert not refusal.stdout and 'requires host trust for declaring module' in refusal.stderr
                report['rejections'].append(label)
            refusal = run(strategy+'-foreign-reference', [lake,'env','lean','--run',
                HERE.parents[1]/'results/Reference.lean',path,'surface_export','0,5'],True)
            assert 'foreign' in refusal.stderr
            report['rejections'].append(strategy+'-foreign-reference')
            for case in cases:
                directory = out/(strategy+'-'+case['id']); directory.mkdir()
                (directory/'provider.vive').write_text(model_source(case))
                model_library = directory/'library.vive'
                model_library.write_text(wrapper.replace('../exit-policy-foreign.vive','provider.vive'))
                if args.binding == 'direct': model_library = directory/'provider.vive'
                model = generate(source, model_library, directory, strategy)
                observed = json.loads(run(strategy+'-'+case['id']+'-ref',
                    [lake,'env','lean','--run',HERE.parents[1]/'results/Reference.lean',
                     model,'surface_export',','.join(map(str,inputs(case)))]).stdout)
                assert observed == reference_expected(case), (case['id'],observed,reference_expected(case))
                report['reference'].append(dict(strategy=strategy,id=case['id'],observed=observed))
            c = out/(strategy+'.c')
            c.write_text(run(strategy+'-emit', [native,'export',path,'surface_export',
                'vive_exit_policy','--trust-foreign-module',PROVIDER]).stdout)
            for profile, flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':
                    ['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                label = strategy+'-'+profile; binary = out/label
                run(label+'-compile',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,
                    HERE.parent/'exit-policy-adapter.c','-o',binary])
                observations = []
                for case in cases:
                    observed = json.loads(run(label+'-'+case['id'],[binary,*inputs(case),*controls(case)]).stdout)
                    assert observed == case['expected'], (label,case['id'],observed,case['expected'])
                    observations.append(dict(id=case['id'],observed=observed))
                report['native'][label]=observations; save()
        interface = query(library,lake=lake)
        if args.owner_helpers and not args.owner_helper_propagation:
            for case in json.loads((HERE.parent/'helpers/rejections.json').read_text())['cases']:
                assert source.count(case['replace']) == 1, case['id']
                rejected_source = source.replace(case['replace'], case['with_text'])
                try:
                    Checked(rejected_source, CoreLibrary(library,interface,out))
                except Diagnostic as error:
                    assert error.code == case['diagnostic'], (case['id'], error.record())
                    report['rejections'].append(dict(id=case['id'],diagnostic=error.record()))
                else:
                    raise AssertionError((case['id'],'unexpected acceptance'))
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            rejected_source = case['source']
            if args.binding == 'direct':
                for old, new in (('open_owner','open_resource'),('read_owner','read_resource'),('close_owner','finish_resource')):
                    rejected_source = rejected_source.replace(old, new)
            if case['id'] == 'owner-loop':
                # This unchanged historical unsupported fixture is now admitted.
                # Its old evidence remains historical; the new loop corpus checks behavior.
                for strategy in ('inline','shared'):
                    directory = out/('promoted-owner-loop-'+strategy); directory.mkdir()
                    promoted = generate(rejected_source, library, directory, strategy)
                    run('promoted-owner-loop-'+strategy, [checker,'check',promoted])
                report.setdefault('promoted_sources', []).append(dict(
                    id=case['id'], previous='S_RESOURCE', current='Core-admitted',
                    strategies=['inline','shared'], behavior_corpus='surface/tests/resources/loops/'))
                continue
            try:
                Checked(rejected_source, CoreLibrary(library,interface,out))
            except Diagnostic as error:
                assert error.code == case['diagnostic'], (case['id'],error.record())
                report['rejections'].append(dict(id=case['id'],diagnostic=error.record()))
            else:
                raise AssertionError((case['id'],'unexpected acceptance'))
        report.update(status='passed', passed=True, case_count=len(cases),
                      strategies=['inline','shared'], limitations=[
            'Explicit ordinary finalization; generated cleanup only for modeled Surface traps.',
            'Checked providers compare outcomes/custody; native stdio adapter independently observes events.',
            'No Core Fault/native fault/cancellation cleanup, general loans or multiple live owners.',
            'Foreign provider grant remains explicit; renderer, C toolchain and OS adapter are trusted.'])
        save(); print('PASS: 26 reference, 78 native observations and all source/grant refusals')
        return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));save();print('FAIL:',error);return 1


if __name__ == '__main__':
    raise SystemExit(main())
