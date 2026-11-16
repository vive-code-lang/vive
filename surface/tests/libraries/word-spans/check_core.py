#!/usr/bin/env python3
"""Qualify frozen direct-Core span observations; proposed Source remains unrun."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
FREEZE = '2d46327e5'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--projection-freeze', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    projection = git('rev-parse', args.projection_freeze)
    report = dict(status='running', source_revision=revision, core_tools_built_from=build,
        behavior_freeze=FREEZE, projection_freeze=projection, commands=[], provider_admissions=0,
        core_reference_observations=0, adapter_reference_observations=0,
        byte_binding_refusals=[], observations=[], source_execution=False, native_execution=False,
        limits='Direct Core/reference only. Prospective Source oracles, host-negative tape, '
               'effects and native guards are not executed or qualified by this receiver.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed during qualification')
        require(not git('status', '--porcelain', '--', 'core', 'surface/tools',
                        str(HERE.relative_to(ROOT))), 'guarded sources dirty')

    def run(label, argv, cwd=ROOT):
        result = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, capture_output=True, timeout=180)
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        require(result.returncode == 0 and not result.stderr, label+': '+result.stderr[-2000:])
        return result.stdout

    def observe(label, program, rows, expected):
        path = out/(label+'-inputs.json'); path.write_text(json.dumps(rows)+'\n')
        answer = json.loads(run(label+'-reference', [lake, 'env', 'lean', '--run',
            HERE/'SpanReference.lean', program, path], cwd=CORE))
        observations = []
        for row, result in zip(rows, expected):
            fault = result['fault']
            message = (str(HERE/'provider.vive')+':'+str(fault['line'])+
                       ": fault in procedure '"+fault['procedure']+"'") if fault else None
            observations.append(dict(id=row['id'], ok=result['ok'], words=result['words'], fault=message,
                allocations=0, owners_created=0, owners_released=[], elements_held=0, byte_regions=[]))
        same(answer, observations, label+': actual Core observations differ from frozen answers')
        report['observations'].append(dict(subject=label, inputs=rows, expected=observations, actual=answer))
        report[label+'_reference_observations'] = len(rows)
        unchanged(); save()

    save()
    try:
        unchanged(); require(not git('diff', build, revision, '--', 'core'), 'Core differs from tool build')
        for freeze, names in ((FREEZE, ('behavior.json', 'host-boundary.json', 'provider.vive', 'CONTRACT.md')),
                              (projection, ('observation-corrections.json', 'error-observer.vive'))):
            for name in names:
                path = HERE/name
                require(subprocess.check_output(['git', 'show', freeze+':'+path.relative_to(ROOT).as_posix()],
                    cwd=ROOT) == path.read_bytes(), 'changed frozen input '+name)
        contract = json.loads((HERE/'behavior.json').read_text())
        corrections = json.loads((HERE/'observation-corrections.json').read_text())['corrections']
        by_id = {r['id']: r for r in contract['cases']}
        require(len(by_id) == len(contract['cases']) == 43, 'duplicate or missing frozen case')
        projected = {r['case']: r for r in corrections}
        require(len(projected) == len(corrections) == 5, 'duplicate or missing projection')
        for id, correction in projected.items():
            same(by_id[id]['core'], correction['original_core'], 'projection changed original oracle')
        for name in ('provider.vive', 'error-observer.vive'):
            run(name+'-admit', [CORE/'.lake/build/bin/vive', 'check', HERE/name]); report['provider_admissions'] += 1
        interface = json.loads(run('provider-declarations', [CORE/'.lake/build/bin/declarations', HERE/'provider.vive']))
        report['declarations'] = interface
        # Current byte authority must not admit a span by erasing its carrier kind.
        sys.path.insert(0, str(ROOT))
        from surface.tests.native import Provider, request
        library = Provider.for_source(HERE/'provider.vive', interface, out)
        for name in ('read_at', 'count_words', 'retry_cap'):
            procedure = next(p for p in interface['procedures'] if p['name'] == name)
            views = [f for f in procedure['formals'] if f['ty'] != {'kind':'word'}]
            require(len(views) == 1, 'wrong span interface shape')
            view, = views
            same(view['ty'], {'kind':'span'}, 'word span changed carrier kind')
            same([view[k] for k in ('entry','ok','err')], [True,True,True], 'span not retained on both ordinary exits')
            require(view.get('loanFrom') is None, 'first connector must not erase a returned loan origin')
            parameters = [f['name'] for f in procedure['formals'] if f['entry']]
            try:
                request('provider-inquiry', path='', action='bind', providerInterface=interface,
                        providerOptions=library.options, callee=name,
                        arguments=[[n, {'kind':'bytes' if n == view['name'] else 'word'}] for n in parameters],
                        successCount=1, errorCount=0)
            except RuntimeError as error:
                require('span' in str(error) and 'bytes' in str(error), 'wrong byte authority refusal')
                report['byte_binding_refusals'].append(dict(procedure=name, error=str(error)))
            else:
                raise RuntimeError('byte binder silently admitted a word span')
        rows = contract['cases']
        expected = [projected[r['id']]['host_core'] if r['id'] in projected else r['core'] for r in rows]
        observe('core', HERE/'provider.vive', rows, expected)
        adapter_rows = [dict(by_id[c['case']], procedure='observe_error', inputs=[]) for c in corrections]
        observe('adapter', HERE/'error-observer.vive', adapter_rows, [c['adapter_core'] for c in corrections])
        unchanged(); report['status'] = 'passed-core-only'; save()
        print('PASS: 43 direct Core observations,5 error-field adapter observations,3 byte-binding refusals;Source/native unrun')
    except Exception as error:
        report.update(status='failed', error=str(error)); save(); print('FAIL:', error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
