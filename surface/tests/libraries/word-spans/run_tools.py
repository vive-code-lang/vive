#!/usr/bin/env python3
"""Replay informed Words body edits with real tools, Core and guarded native C."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
TARGET_CORRECTION = '967984e325c5fb727f11a36f073d357eae2406a2'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--editor-freeze', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)
    runtime = import_module('surface.tests.libraries.word-spans.run_runtime')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build, freeze = (git('rev-parse', item) for item in
                               ('HEAD', args.core_tools_built_from, args.editor_freeze))
    report = dict(status='running', source_revision=revision, core_tools_built_from=build,
        editor_freeze=freeze, commands=[], cases=[], artifacts=[], reference_observations=0,
        native_observations=0, core_admissions=0, stale_refusals=0, invalid_edit_refusals=0,
        target_refusals=0,
        limits='Informed post-prototype finite editor/value histories; no mutation or general host-negative qualification.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed during tools replay')
        require(not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools',
                        'surface/vive', 'surface/tests/cross_layer/processes.py',
                        *[str((HERE/name).relative_to(ROOT)) for name in
                          ('run_tools.py','editor-cases.json','tool-corrections.json','provider.vive','SpanReference.lean',
                           'run_runtime.py','runtime-shapes.json','effects.json','effect-corrections.json')]),
                'guarded source dirty')

    def run(label, argv, code=0, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS':'detect_leaks=1', 'UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label,argv=list(map(norm,argv)),outcome='timeout',
                stdout=norm(error.stdout or ''),stderr=norm(error.stderr or ''))); save()
            raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        require(result.returncode == code, label+': '+str(result.returncode)+' '+result.stderr[-2000:])
        require(not result.stderr if code == 0 else not result.stdout, label+': wrong output stream')
        return result.stdout if code == 0 else result.stderr

    def cli(label, action, source, provider, extra=(), code=0, json_reply=True):
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake] if provider else []
        text = run(label, [sys.executable, ROOT/'surface/vive', *action, source, *extra, *options], code)
        return json.loads(text) if json_reply else text

    def stale(label, source, entry, provider, expected, fragment):
        before = {path:(path.read_bytes(),path.stat().st_mode & 0o777) for path in protected}
        answer = cli(label, ['edit','apply'], source, provider,
            ['--entry', entry, '--expect', expected, '--body-file', fragment], code=2)
        require(answer.get('code') == 'E_STALE', label+': wrong stale refusal')
        require({path:(path.read_bytes(),path.stat().st_mode & 0o777) for path in protected} == before,
                label+': stale refusal changed a protected source')
        report['stale_refusals'] += 1

    def execute(label, directory, source, provider, strategy, rows, state, shape):
        directory.mkdir()
        program, mapping = directory/'program.vive', directory/'program.map.json'
        cli(label+'-emit', ['emit-core-export'], source, provider,
            ['--entry','run','--calls',strategy,'--output',program,'--map',mapping], json_reply=False)
        run(label+'-admit', [CORE/'.lake/build/bin/vive','check',program]); report['core_admissions'] += 1
        declaration = json.loads(run(label+'-declarations', [CORE/'.lake/build/bin/declarations',program]))
        runtime.check_declaration(declaration, {**shape, 'id':label}, runtime.load('runtime-shapes.json'))
        inputs = [dict(id=r['id'], procedure='surface_export', **{k:r[k] for k in ('backing','begin','end','inputs')}) for r in rows]
        path = directory/'inputs.json'; path.write_text(json.dumps(inputs)+'\n')
        actual = json.loads(run(label+'-reference', [lake,'env','lean','--run',HERE/'SpanReference.lean',program,path], cwd=CORE))
        expected = [dict(id=r['id'], **runtime.project(r[state], shape), fault=None, allocations=0,
            owners_created=0, owners_released=[], elements_held=0, byte_regions=[]) for r in rows]
        same(actual, expected, label+': Reference mismatch')
        report['reference_observations'] += len(rows)
        generated = run(label+'-export', [CORE/'.lake/build/bin/nativeC','export',program,'surface_export',runtime.SYMBOL])
        (directory/'generated.c').write_text(generated)
        observer = directory/'observer.c'; observer.write_text(runtime.render_observer(rows, shape))
        native = []
        for mode, flags in runtime.MODES.items():
            binary = directory/(mode+'.bin')
            run(label+'-'+mode+'-build', ['clang-18','-std=c11',*flags,
                '-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
                '-I',CORE/'runtime',observer,'-Wl,--wrap=malloc','-Wl,--wrap=calloc',
                '-Wl,--wrap=realloc','-Wl,--wrap=free','-o',binary])
            for placement in ('left','right'):
                for index, row in enumerate(rows):
                    answer = json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'], [binary,index,placement]))
                    wanted = dict(**runtime.project(row[state], shape), trace=[], allocations=0, frees=0, unchanged_input=True)
                    same(answer, wanted, label+': native mismatch')
                    native.append(dict(mode=mode, placement=placement, case=row['id'], actual=answer))
                    report['native_observations'] += 1
        report['artifacts'].append(dict(subject=label, core=program.read_text(), declarations=declaration,
            mapping=json.loads(mapping.read_text()), inputs=inputs, reference=actual, native=native))
        unchanged(); save()

    save()
    try:
        unchanged(); require(not git('diff',build,revision,'--','core'),'Core differs from actual tool build')
        path = HERE/'editor-cases.json'
        for name in ('editor-cases.json','provider.vive'):
            frozen_path = HERE/name
            require(subprocess.check_output(['git','show',freeze+':'+frozen_path.relative_to(ROOT).as_posix()],cwd=ROOT)
                    == frozen_path.read_bytes(),'changed editor/provider freeze: '+name)
        contract = json.loads(path.read_text())
        correction = json.loads((HERE/'tool-corrections.json').read_text())
        correction_path = (HERE/'tool-corrections.json').relative_to(ROOT).as_posix()
        require(subprocess.check_output(['git','show',TARGET_CORRECTION+':'+correction_path],cwd=ROOT)
                == (HERE/'tool-corrections.json').read_bytes(), 'changed grouped-export correction')
        same(correction['corrected_expected_codes'], {'existing':'S_OUTPUT_EXISTS','absent':'S_EXPORT_GROUP'},
             'unreviewed target refusal correction')
        report['target_correction'] = correction
        report['target_correction_freeze'] = git('rev-parse',TARGET_CORRECTION)
        require(len(contract['cases']) == 3 and len({c['id'] for c in contract['cases']}) == 3 and
                sum(len(c['observations']) for c in contract['cases']) == 16, 'editor corpus coverage differs')
        for case in contract['cases']:
            directory = out/case['id']; directory.mkdir()
            for name, text in case['files'].items():
                file = directory/name; file.parent.mkdir(parents=True,exist_ok=True)
                file.write_text(text); file.chmod(contract['file_mode'])
            source, subject = directory/'source.vive', directory/case['edit_file']
            fragment = directory/'body.txt'
            provider = directory/'provider.vive' if case['provider'] else None
            if provider:
                provider.write_text('import '+os.path.relpath(HERE/'provider.vive',directory)+'\n')
            protected = [directory/name for name in case['files']]
            if provider:
                protected.append(provider)
            shape = dict(input_kinds=['span']+['word']*case['shape']['scalars'],
                         output_fields=['value'] if case['shape']['outputs']==1 else ['tag','value'],
                         result_kind='bool' if case['shape']['outputs']==1 else 'tagged')
            before = None
            for state in ('original','edited'):
                label = case['id']+'-'+state
                if state == 'edited':
                    target = cli(label+'-target', ['edit','inspect'],subject,provider,['--entry',case['edit_entry']])
                    fragment.write_text(case['after_body'])
                    applied = cli(label+'-apply',['edit','apply'],subject,provider,
                        ['--entry',case['edit_entry'],'--expect',target['revision'],'--body-file',fragment])
                    require(applied['status']=='applied' and applied['revision']!=target['revision'],'edit not applied')
                    stale(label+'-stale-target',subject,case['edit_entry'],provider,target['revision'],fragment)
                    if subject != source:
                        stale(label+'-stale-root',source,'run',provider,before['inspection']['revision'],fragment)
                    fragment.write_text(case['invalid_body'])
                    protected_before = {path:(path.read_bytes(),path.stat().st_mode & 0o777) for path in protected}
                    invalid = cli(label+'-invalid',['edit','apply'],subject,provider,
                        ['--entry',case['edit_entry'],'--expect',applied['revision'],'--body-file',fragment],code=2)
                    require(invalid.get('diagnostic',{}).get('code')==case['invalid_code'],'wrong invalid-edit refusal')
                    require({path:(path.read_bytes(),path.stat().st_mode & 0o777) for path in protected} == protected_before,
                            'invalid edit changed protected source bytes or permissions')
                    report['invalid_edit_refusals'] += 1
                check = cli(label+'-check',['check'],source,provider)
                api = cli(label+'-api',['api'],source,provider,['--entry','run'])
                runtime.check_api(api, {**shape, 'entry':'run', 'expected_profile':'scalar-0-readonly-words'})
                inspection = cli(label+'-inspect',['edit','inspect'],source,provider,['--entry','run'])
                extra = ['--core-library',provider,'--core-query','compiled','--lake',lake] if provider else []
                context = json.loads(run(label+'-context',[sys.executable,ROOT/'surface/tools/context.py',source,
                    '--entry','run','--format','structured',*extra]))
                require(check['status']=='checked' and inspection['validation']=='surface-check-passed','tools failed validation')
                require(api['profile']==context['profile']==inspection['profile']=='scalar-0-readonly-words','wrong Words tool profile')
                require(inspection['core_admission']==context['boundaries']['core_admission']=='not-run','tools overstated Core admission')
                record = dict(case=case['id'],state=state,api=api,context=context,inspection=inspection,
                              files={name:(directory/name).read_text() for name in case['files']})
                if before:
                    same(api['fingerprint'],before['api']['fingerprint'],'body edit changed public API')
                    require(context['revision']!=before['context']['revision'],'context missed body edit')
                else:
                    before = record
                report['cases'].append(record)
                for strategy in ('inline','shared'):
                    execute(label+'-'+strategy,directory/(state+'-'+strategy),source,provider,strategy,
                            case['observations'],state,shape)
            if provider:
                current = cli(case['id']+'-current',['edit','inspect'],source,provider,['--entry','run'])
                retarget = directory/'retarget.vive'; retarget.write_bytes(provider.read_bytes())
                protected.append(retarget)
                stale(case['id']+'-retarget',source,'run',retarget,current['revision'],fragment)
                provider.write_text(provider.read_text()+'# private source revision change\n')
                stale(case['id']+'-provider-stale',source,'run',provider,current['revision'],fragment)
            for name in case['files']:
                file = directory/name
                require(file.stat().st_mode & 0o777 == contract['file_mode'],'editor changed file mode')
                require(not list(file.parent.glob('.*.edit-*')),'editor temporary leaked')
            unchanged(); save()
        # Public scalar-only targets must refuse a checked provider-free Words root.
        case = next(c for c in contract['cases'] if not c['provider'])
        directory = out/case['id']; source = directory/'source.vive'
        for present in (True,False):
            state = 'existing' if present else 'absent'
            for action in ('emit-core','run','build'):
                product, mapping = directory/(action+'-'+state+'.keep'), directory/(action+'-'+state+'.map')
                if present:
                    product.write_bytes(b'keep-product'); mapping.write_bytes(b'keep-map')
                error = cli('target-'+action+'-'+state,[action],source,None,
                    ['--entry','run','--output',product,'--map',mapping],code=2)
                require(error['diagnostic']['code']=='S_VIEW','wrong standalone span refusal')
                if present:
                    require(product.read_bytes()==b'keep-product' and mapping.read_bytes()==b'keep-map','refused target overwrote output')
                else:
                    require(not product.exists() and not mapping.exists(),'refused target created output')
                report['target_refusals'] += 1
            grouped = directory/('grouped-'+state)
            if present:
                grouped.mkdir(); (grouped/'keep.txt').write_text('keep')
            error = json.loads(run('target-grouped-'+state,[sys.executable,ROOT/'surface/vive','emit-core-exports',source,
                '--entry','run','--output-dir',grouped],code=2))
            require(error.get('code',error.get('diagnostic',{}).get('code'))==correction['corrected_expected_codes'][state],
                    'wrong grouped span refusal')
            if present:
                require({p.name:p.read_bytes() for p in grouped.iterdir()}=={'keep.txt':b'keep'},'refused group published files')
            else:
                require(not grouped.exists(),'refused group created output directory')
            report['target_refusals'] += 1
        same([report[key] for key in ('reference_observations','native_observations','core_admissions',
              'stale_refusals','invalid_edit_refusals','target_refusals')], [64,384,12,8,3,8],
             'editor execution coverage differs from authored scope')
        unchanged(); report['status']='passed'; save()
        print('PASS:',report['reference_observations'],'Reference/',report['native_observations'],
              'native editor observations;',report['stale_refusals'],'stale/',report['invalid_edit_refusals'],
              'invalid/',report['target_refusals'],'target refusals')
    except Exception as error:
        report.update(status='failed',error=str(error)); save(); print('FAIL:',error,file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
