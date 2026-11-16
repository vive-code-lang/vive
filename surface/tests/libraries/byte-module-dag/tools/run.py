"""Public Source DAG edits and six independently frozen post-edit byte histories."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths

CORE = ROOT / 'core'
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('out', type=Path)
p.add_argument('--head', required=True)
a = p.parse_args()
OUT = a.out.resolve()
OUT.mkdir(parents=True, exist_ok=False)
TOOLS = {name: CORE / '.lake/build/bin' / name for name in ['surfaceCompiler', 'vive', 'nativeC']}
TOOLS.update(lake=ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake',
             cc=Path(shutil.which('gcc')).resolve())


def require(value, why):
    if not value:
        raise ValueError(why)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def head():
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()


inputs = [*compiler_paths(ROOT),
          *sorted((ROOT / 'surface/tools').glob('*.py')),
          *sorted(f for f in HERE.parent.rglob('*') if f.is_file() and '__pycache__' not in f.parts),
          ROOT / 'surface/std/bytes.vive', ROOT / 'surface/std/be.vive']
identities = {str(f.relative_to(ROOT)): digest(f) for f in inputs}
report = dict(status='running', head=a.head, inputs=identities,
              tools={name: dict(path=str(path), sha256=digest(path)) for name, path in TOOLS.items()},
              commands=[], events=[], snapshots={}, reference=[], native=[], cleanup=[])


def save():
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def guard():
    require(head() == a.head, 'HEAD changed during qualification')
    require(all(digest(ROOT / name) == value for name, value in identities.items()), 'input changed')
    require(all(digest(TOOLS[name]) == value['sha256'] for name, value in report['tools'].items()),
            'captured Core/tool changed')


def run(label, argv, *, code=0, cwd=ROOT, parsed=False):
    guard()
    result = subprocess.run(list(map(str, argv)), cwd=cwd, capture_output=True, text=True, timeout=180)
    report['commands'].append(dict(label=label, argv=list(map(str, argv)), cwd=str(cwd),
        returncode=result.returncode, stdout=result.stdout, stderr=result.stderr))
    save()
    require(result.returncode == code, label + ': ' + result.stderr[-3000:])
    guard()
    return json.loads(result.stdout if code == 0 else result.stderr) if parsed else result.stdout


def cli(label, action, source, entry, *more, code=0):
    return run(label, [sys.executable, ROOT / 'surface/vive', *action, source,
        '--entry', entry, *more], code=code, parsed=True)


def context(label, source, entry):
    return run(label, [sys.executable, '-m', 'surface.tools.context', source,
        '--entry', entry, '--dependencies', '--format', 'structured'], parsed=True)


def files(project):
    return {str(f.relative_to(project)): f.read_text() for f in sorted(project.rglob('*.vive'))}


def observer(rows, width):
    lines = ['#include "expected.h"', '#include <inttypes.h>', '#include <stdio.h>', 'int main(void) {']
    for row in rows:
        backing = [165, *row['bytes'], 90]
        outputs = ['r' + str(i) for i in range(width)]
        args = ['data+1', str(len(row['bytes'])), *['UINT64_C(' + str(v) + ')' for v in row['inputs']],
                *['&' + v for v in outputs]]
        lines.extend(['{', 'uint8_t data[]={' + ','.join(map(str, backing)) + '};',
            *['uint64_t ' + v + '=UINT64_C(' + str(987654321+i) + ');' for i, v in enumerate(outputs)],
            'bool ok=vive_byte_values(' + ','.join(args) + ');',
            'printf("{\\"id\\":\\"' + row['id'] + '\\",\\"ok\\":%s,\\"raw_outputs\\":[",ok?"true":"false");'])
        lines.extend('printf("' + (',' if i else '') + '%" PRIu64,' + v + ');' for i, v in enumerate(outputs))
        lines.append('printf("],\\"bytes\\":[");')
        lines.extend('printf("' + (',' if i else '') + '%u",(unsigned)data[' + str(i+1) + ']);'
                     for i in range(len(row['bytes'])))
        lines.extend(['printf("],\\"canaries\\":%s}\\n",data[0]==165&&data[' + str(len(backing)-1) + ']==90?"true":"false");', '}'])
    return '\n'.join([*lines, 'return 0;', '}']) + '\n'


try:
    guard()
    for name in identities:
        target = OUT / 'captured' / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target)
    plan = json.loads((HERE / 'CASES.json').read_text())
    events = {row['id']: row for row in plan['events']}
    report['limits'] = plan['limits']
    projects = {}
    initial = {}
    for family, entry in [('diamond', 'twice'), ('sibling', 'paint_put')]:
        project = OUT / 'projects' / family
        project.mkdir(parents=True)
        if family == 'diamond':
            for f in (HERE.parent / 'diamond').glob('*.vive'):
                shutil.copy2(f, project / f.name)
            source = project / 'source.vive'
        else:
            shutil.copy2(HERE.parent / 'sibling.vive', project / 'sibling.vive')
            (project / 'std').mkdir()
            for name in ['bytes', 'be']:
                shutil.copy2(ROOT / 'surface/std' / (name + '.vive'), project / 'std' / (name + '.vive'))
            source = project / 'sibling.vive'
        projects[family] = (project, source, entry)
        before = files(project)
        require(cli(family+'-check', ['check'], source, entry)['status'] == 'checked', 'normal check')
        api = cli(family+'-api', ['api'], source, entry)
        inspected = cli(family+'-inspect', ['edit', 'inspect'], source, entry)
        described = context(family+'-context', source, entry)
        require(inspected['revision'] == described['revision'] and
                inspected['revision_scope'] == 'complete-module-source-graph', 'root scope/revision')
        require(inspected['validation'] == described['validation'] == 'surface-check-passed', 'checked tools')
        require(files(project) == before, 'read-only tools mutation')
        initial[family] = dict(files=before, api=api, inspect=inspected, context=described)
    require(set(initial['diamond']['context']['functions']) ==
            {'twice', 'left.bump', 'right.bump', 'cell.bump'}, 'exact shared dependency closure')
    for name in ['twice', 'left.bump', 'right.bump', 'cell.bump']:
        require(initial['diamond']['context']['functions'][name]['parameters'][0] == ['input', 'Bytes', 'edit'],
                'explicit mutable dependency mode')
    report['snapshots']['initial'] = initial
    report['events'].append('T01')

    for event, family in [('T02', 'diamond'), ('T06', 'sibling')]:
        project, source, entry = projects[family]
        target = project / Path(events[event]['file']).relative_to(family)
        selected = events[event]['entry']
        inspected = cli(event+'-imported-inspect', ['edit', 'inspect'], target, selected)
        before = files(project)
        body = OUT / (event + '.body')
        body.write_text(events[event]['body'])
        applied = cli(event+'-apply', ['edit', 'apply'], target, selected,
            '--expect', inspected['revision'], '--body-file', body)
        require(applied['status'] == 'applied', 'imported edit applied')
        after = files(project)
        changed = {name for name in after if after[name] != before[name]}
        require(changed == {str(target.relative_to(project))}, 'exact physical edited file')
        require(cli(event+'-root-api', ['api'], source, entry) == initial[family]['api'], 'body-stable root API')
        refreshed = context(event+'-fresh-context', source, entry)
        require(refreshed['revision'] != initial[family]['inspect']['revision'], 'dependency revision invalidated')
        canonical = 'cell.bump' if family == 'diamond' else 'std.bytes.fill'
        require(refreshed['functions'][canonical]['body'] == events[event]['body'], 'fresh imported body')
        report['snapshots'][event] = dict(context=refreshed, applied=applied, files=after)
        report['events'].append(event)
        stale = cli(event+'-stale-root', ['edit', 'apply'], source, entry,
            '--expect', initial[family]['inspect']['revision'], '--body-file', body, code=2)
        require(stale['code'] == 'E_STALE' and files(project) == after, 'stale root refused without mutation')
    report['events'].append('T03')

    project, source, entry = projects['diamond']
    before = files(project)
    denied = cli('qualified-import-inspect', ['edit', 'inspect'], source, 'cell.bump', code=2)
    require(denied['code'] == 'E_ENTRY' and files(project) == before, 'root cannot select imported body')
    fresh = cli('qualified-root-inspect', ['edit', 'inspect'], source, entry)
    denied = cli('qualified-import-apply', ['edit', 'apply'], source, 'cell.bump',
        '--expect', fresh['revision'], '--body-file', OUT / 'T02.body', code=2)
    require(denied['code'] == 'E_ENTRY' and files(project) == before, 'root cannot edit imported body')
    report['events'].append('T04')
    target = project / 'cell.vive'
    inspected = cli('invalid-import-inspect', ['edit', 'inspect'], target, 'bump')
    body = OUT / 'T05.body'
    body.write_text(events['T05']['body'])
    refused = cli('invalid-import-apply', ['edit', 'apply'], target, 'bump',
        '--expect', inspected['revision'], '--body-file', body, code=2)
    require(refused['diagnostic']['code'] == 'S_TYPE' and files(project) == before, 'invalid edit no publication')
    report['events'].append('T05')

    # Each domain actor starts from its own exact original graph.
    for event in ['T07', 'T08']:
        project = OUT / 'projects' / event
        project.mkdir()
        for name, text in initial['diamond']['files'].items():
            (project / name).write_text(text)
        source = project / 'source.vive'
        original = cli(event+'-inspect', ['edit', 'inspect'], source, 'twice')
        api = cli(event+'-before-api', ['api'], source, 'twice')
        target = project / 'types.vive'
        old, new = events[event]['replace']
        require(old in target.read_text(), 'domain actor applies')
        target.write_text(target.read_text().replace(old, new))
        edited = files(project)
        changed_api = cli(event+'-after-api', ['api'], source, 'twice')
        require((changed_api == api) == (event == 'T07'), 'selected versus unused domain API')
        current = context(event+'-fresh-context', source, 'twice')
        require(current['revision'] != original['revision'], 'complete domain source freshness')
        require('types.Unused' not in current['domains'], 'unused domain omitted from selective closure')
        stale = cli(event+'-stale-root', ['edit', 'apply'], source, 'twice',
            '--expect', original['revision'], '--body-file', OUT / 'T02.body', code=2)
        require(stale['code'] == 'E_STALE' and files(project) == edited, 'domain stale edit no publication')
        report['snapshots'][event] = dict(context=current, api=changed_api, files=edited)
        report['events'].append(event)

    rows = plan['runtime']
    require(len(rows) == 6, 'six separate frozen edited histories')
    for family in ['diamond', 'sibling']:
        _, source, _ = projects[family]
        for entry in dict.fromkeys(row['entry'] for row in rows if row['family'] == family):
            cohort = [row for row in rows if row['family'] == family and row['entry'] == entry]
            width = 1 if family == 'diamond' else 2
            for route in ['inline', 'shared']:
                label = family+'-'+entry+'-'+route
                folder = OUT / label
                folder.mkdir()
                program = folder / 'program.vive'
                run(label+'-emit', [sys.executable, ROOT / 'surface/vive', 'emit-core-export', source,
                    '--entry', entry, '--calls', route, '--output', program])
                run(label+'-check', [TOOLS['vive'], 'check', program])
                tape = folder / 'inputs.json'
                tape.write_text(json.dumps(cohort))
                observed = json.loads(run(label+'-reference', [TOOLS['lake'], 'env', 'lean', '--run',
                    HERE.parent / 'Reference.lean', program, 'surface_export', tape], cwd=CORE))
                expected = [dict(id=row['id'], ok=row['words'] is not None, words=row['words'] or [], fault=None,
                    bytes=row['final_bytes'], memory_count=1, allocations=0, owners_created=0,
                    owners_released=[], elements_held=0) for row in cohort]
                require(observed == expected, label+' Reference mismatch '+repr(observed))
                report['reference'].extend(dict(route=route, **row) for row in observed)
                (folder / 'generated.c').write_text(run(label+'-export', [TOOLS['nativeC'], 'export', program,
                    'surface_export', 'vive_byte_values']))
                formals = ['uint8_t *', 'size_t', *['uint64_t']*len(cohort[0]['inputs']), *['uint64_t *']*width]
                (folder / 'expected.h').write_text('#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n'
                    'bool vive_byte_values('+','.join(formals)+');\n')
                (folder / 'observer.c').write_text(observer(cohort, width))
                for optimization in ['O0', 'O3']:
                    binary = folder / ('observe-'+optimization)
                    run(label+'-'+optimization+'-compile', [TOOLS['cc'], '-std=c11', '-'+optimization,
                        '-Wall', '-Wextra', '-I', CORE / 'runtime', '-I', folder, '-include', folder / 'expected.h',
                        folder / 'generated.c', folder / 'observer.c', '-o', binary])
                    observed = [json.loads(line) for line in run(label+'-'+optimization, [binary]).splitlines()]
                    expected = [dict(id=row['id'], ok=row['words'] is not None,
                        raw_outputs=row['words'] if row['words'] is not None else [987654321+i for i in range(width)],
                        bytes=row['final_bytes'], canaries=True) for row in cohort]
                    require(observed == expected, label+' native mismatch '+repr(observed))
                    report['native'].extend(dict(route=route, optimization=optimization, **row) for row in observed)
                    active = subprocess.check_output(['ps', '-eo', 'args'], text=True)
                    require(not any(str(binary) in line for line in active.splitlines()), 'owned executable active')
                    stat = binary.stat()
                    binary.unlink()
                    report['cleanup'].append(dict(path=str(binary), logical_bytes=stat.st_size, allocated_bytes=stat.st_blocks*512))
                    save()
    require(set(report['events']) == set(events), 'complete frozen tool events')
    require(len(report['reference']) == 12 and len(report['native']) == 24 and len(report['cleanup']) == 12,
            'complete separate edited runtime')
    guard()
    report['status'] = 'passed'
    save()
    print(json.dumps(dict(status='passed', events=len(events), commands=len(report['commands']), Reference=12, native=24)))
except Exception as error:
    report.update(status='failed', error=str(error))
    save()
    raise
