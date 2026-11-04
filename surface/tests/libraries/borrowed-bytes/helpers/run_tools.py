#!/usr/bin/env python3
"""Replay frozen helper imports, both editors and actual Core/native products."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT/'core'
SYNTAX = HERE.parent/'syntax'
FREEZE = '517470055'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    report = dict(status='running', source_revision=revision, core_tools_built_from=build,
        freeze=FREEZE, commands=[], cases=[], artifacts=[], reference_observations=0,
        native_observations=0, core_admissions=0, storage_admissions=0,
        stale_refusals=0, invalid_edit_refusals=0, collision_refusals=0,
        limits='Informed post-prototype normal-tool/import/editor controls. Storage/custom-name '
               'additions are admission-only; no performance, general borrow or native theorem claim.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'
        path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
        require(not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools',
                        str(HERE.relative_to(ROOT)), str((HERE/'Observe.lean').relative_to(ROOT)),
                        str((SYNTAX/'position_observer.c').relative_to(ROOT))), 'guarded sources dirty')

    def run(label, argv, code=0, cwd=ROOT):
        result = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, capture_output=True,
            timeout=180, env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        require(result.returncode == code, label+': '+str(result.returncode)+' '+result.stderr[-2000:])
        require(not result.stderr if code == 0 else not result.stdout, label+': unexpected output stream')
        return result.stdout if code == 0 else result.stderr

    def cli(label, action, source, provider, extra=(), code=0, json_reply=True):
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake] if provider else []
        text = run(label, [sys.executable, ROOT/'surface/vive', *action, source, *extra, *options], code)
        return json.loads(text) if json_reply else text

    def stale(label, source, entry, provider, revision, fragment):
        answer = cli(label, ['edit', 'apply'], source, provider,
            ['--entry', entry, '--expect', revision, '--body-file', fragment], code=2)
        require(answer.get('code') == 'E_STALE', label+': wrong freshness refusal')
        report['stale_refusals'] += 1

    def execute(label, directory, source, provider, strategy, rows, outputs):
        directory.mkdir()
        program, mapping = directory/'program.vive', directory/'program.map.json'
        cli(label+'-emit', ['emit-core-export'], source, provider,
            ['--entry', 'run', '--calls', strategy, '--output', program, '--map', mapping], json_reply=False)
        run(label+'-admit', [CORE/'.lake/build/bin/vive', 'check', program])
        report['core_admissions'] += 1
        inputs = [dict(id=r['id'], bytes=list(bytes.fromhex(r['hex'])), inputs=[]) for r in rows]
        cases = directory/'inputs.json'; cases.write_text(json.dumps(inputs)+'\n')
        observed = json.loads(run(label+'-reference', [lake, 'env', 'lean', '--run',
            HERE/'Observe.lean', program, 'surface_export', cases], cwd=CORE))
        expected = [dict(id=r['id'], ok=r['ok'], words=r['words'], fault=None,
                         unchanged_memory=True, allocations=0) for r in rows]
        require(observed == expected, label+': reference mismatch '+str(observed))
        report['reference_observations'] += len(rows)
        generated = run(label+'-export', [CORE/'.lake/build/bin/nativeC', 'export',
                                        program, 'surface_export', 'vive_helper_entry'])
        params = 'const uint8_t *data,size_t length,uint64_t first,uint64_t last,uint64_t mode,uint64_t *a'
        if outputs == 2:
            params += ',uint64_t *b'
        actuals = 'data,length,a'+(',b' if outputs == 2 else '')
        bridge = directory/'generated.c'
        bridge.write_text('#define _GNU_SOURCE\n'+generated+'\nbool vive_position('+params+
                          ') {return vive_helper_entry('+actuals+');}\n')
        native = []
        for mode, flags in MODES.items():
            binary = directory/(mode+'.bin')
            run(label+'-'+mode+'-build', ['clang-18', '-std=c11', *flags,
                '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types',
                '-DOUTPUT_WORDS='+str(outputs), '-I', CORE/'runtime', bridge,
                SYNTAX/'position_observer.c', '-o', binary])
            for placement in ('left', 'right'):
                for row in rows:
                    value = json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'],
                        [binary, row['hex'], 0, 0, 0, placement]))
                    require(value == dict(ok=row['ok'], words=row['words'], trace=[]),
                            label+': native mismatch '+str((row, value)))
                    native.append(dict(mode=mode, placement=placement, case=row['id'], observed=value))
                    report['native_observations'] += 1
        report['artifacts'].append(dict(subject=label, core=program.read_text(),
            mapping=json.loads(mapping.read_text()), inputs=inputs, reference=observed, native=native))
        save(); unchanged()

    save()
    try:
        unchanged()
        require(not git('diff', build, revision, '--', 'core'), 'Core differs from tool build')
        path = HERE/'tool-cases.json'
        require(subprocess.check_output(['git', 'show', FREEZE+':'+path.relative_to(ROOT).as_posix()],
            cwd=ROOT) == path.read_bytes(), 'changed tool freeze')
        contract = json.loads(path.read_text())
        run('clang-version', ['clang-18', '--version'])
        for case in contract['cases']:
            directory = out/case['id']; directory.mkdir()
            for name, text in case['files'].items():
                file = directory/name; file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(text); file.chmod(contract['file_mode'])
            source, subject = directory/'source.vive', directory/case['edit_file']
            provider = directory/'provider.vive' if case['provider'] else None
            if provider:
                provider.write_bytes((HERE/'provider.vive').read_bytes())
            fragment = directory/'body.txt'
            before = None
            for state in ('original', 'edited'):
                label = case['id']+'-'+state
                if state == 'edited':
                    target = cli(label+'-target-inspect', ['edit', 'inspect'], subject, provider,
                                 ['--entry', case['edit_entry']])
                    fragment.write_text(case['after_body'])
                    applied = cli(label+'-apply', ['edit', 'apply'], subject, provider,
                        ['--entry', case['edit_entry'], '--expect', target['revision'], '--body-file', fragment])
                    require(applied['status'] == 'applied' and applied['revision'] != target['revision'], 'edit not applied')
                    current = subject.read_bytes()
                    stale(label+'-stale-target', subject, case['edit_entry'], provider, target['revision'], fragment)
                    if subject != source:
                        stale(label+'-stale-root', source, 'run', provider, before['inspection']['revision'], fragment)
                    fragment.write_text(case['invalid_body'])
                    invalid = cli(label+'-invalid', ['edit', 'apply'], subject, provider,
                        ['--entry', case['edit_entry'], '--expect', applied['revision'], '--body-file', fragment], code=2)
                    require(invalid.get('diagnostic', {}).get('code') == case['invalid_code'], 'wrong invalid-edit refusal')
                    report['invalid_edit_refusals'] += 1
                    require(subject.read_bytes() == current, 'refused edit changed source')
                checked = cli(label+'-check', ['check'], source, provider)
                require(checked['status'] == 'checked', 'source not checked')
                api = cli(label+'-api', ['api'], source, provider, ['--entry', 'run'])
                inspected = cli(label+'-inspect', ['edit', 'inspect'], source, provider, ['--entry', 'run'])
                context_options = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake] if provider else []
                context = json.loads(run(label+'-context', [sys.executable, ROOT/'surface/tools/context.py',
                    source, '--entry', 'run', '--format', 'structured', *context_options]))
                require(api['profile'] == context['profile'] == inspected['profile'] == 'scalar-0-readonly-bytes', 'wrong normal profile')
                require(context['boundaries']['core_admission'] == inspected['core_admission'] == 'not-run', 'tools overstated admission')
                require(inspected['validation'] == 'surface-check-passed', 'inspection failed')
                record = dict(case=case['id'], state=state, api=api, inspection=inspected, context=context,
                              files={name: (directory/name).read_text() for name in case['files']})
                if before:
                    require(api['fingerprint'] == before['api']['fingerprint'], 'private body edit changed public API')
                    require(context['revision'] != before['context']['revision'], 'context revision missed edit')
                else:
                    before = record
                report['cases'].append(record)
                for strategy in ('inline', 'shared'):
                    execute(label+'-'+strategy, directory/(state+'-'+strategy), source, provider,
                            strategy, case[state], case['outputs'])
                # Physical storage options are internal APIs, not new public CLI flags.
                sys.path.insert(0, str(ROOT))
                from surface.compiler.frontend import Emitter
                from surface.compiler.modules import load
                from surface.compiler.core_calls import CoreLibrary
                from surface.compiler.shared import emit_shared
                interface = json.loads(run(label+'-declarations', [CORE/'.lake/build/bin/declarations', provider])) if provider else None
                library = CoreLibrary.for_source(provider, interface, directory) if provider else None
                value = load(source, library=library)
                for storage in ('temporary', 'lazy'):
                    for strategy in ('inline', 'shared'):
                        options = dict(temporary_outputs=True, lazy_locals=storage == 'lazy')
                        text, _ = (Emitter(value, **options).program_export('run', export_name='custom_entry') if strategy == 'inline'
                                   else emit_shared(value, 'run', export_name='custom_entry', **options))
                        product = directory/(state+'-'+storage+'-'+strategy+'.vive'); product.write_text(text)
                        run(label+'-'+storage+'-'+strategy+'-admit', [CORE/'.lake/build/bin/vive', 'check', product])
                        report['storage_admissions'] += 1
            if provider:
                current = cli(case['id']+'-current', ['edit', 'inspect'], source, provider, ['--entry', 'run'])
                duplicate = directory/'retarget.vive'; duplicate.write_bytes(provider.read_bytes())
                stale(case['id']+'-retarget', source, 'run', duplicate, current['revision'], fragment)
                provider.write_text(provider.read_text()+'\n# checked provider body-source revision change\n')
                stale(case['id']+'-provider-source', source, 'run', provider, current['revision'], fragment)
                product, mapping = directory/'collision.vive', directory/'collision.map.json'
                collision = cli(case['id']+'-collision', ['emit-core-export'], source, provider,
                    ['--entry', 'run', '--export-name', 'read_first', '--output', product, '--map', mapping], code=3)
                require(collision['status'] == 'tool-error' and 'collid' in collision['message'], 'wrong export collision refusal')
                require(not product.exists() and not mapping.exists(), 'collision published products')
                report['collision_refusals'] += 1
            for name in case['files']:
                file = directory/name
                require(file.stat().st_mode & 0o777 == contract['file_mode'], 'file mode changed')
                require(not list(file.parent.glob('.*.edit-*')), 'temporary edit leaked')
            unchanged(); save()
        report['status'] = 'passed'; save()
        print(json.dumps({k: v for k, v in report.items() if k not in ('commands', 'cases', 'artifacts')}))
    except Exception as error:
        report.update(status='failed', error=str(error)); save()
        print('FAIL:', error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
