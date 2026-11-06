#!/usr/bin/env python3
"""Joint fresh G/E/K qualification; no source accountant or tokenizer."""
import argparse
from copy import deepcopy
from functools import lru_cache
from importlib import import_module
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import stat
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process
r = import_module('surface.tests.projection-catalog.runtime')
require, same, decode, unique = r.require, r.same, r.decode, r.unique
BASE = r.HERE + 'accounting/'
PIN = 'ad03ecaa800e0921fd9775e129e3e650cd074acf'
PLAN, CONTROL = BASE + 'PLAN.md', BASE + 'control.vive'
FREEZES = {**r.FREEZES, PLAN: PIN, CONTROL: PIN}
DEPENDENCIES = tuple(dict.fromkeys((*r.DEPENDENCIES, PLAN, CONTROL, BASE + 'qualification.py')))
INITIALIZERS = (*r.INITIALIZERS, BASE + '__init__.py')
PASSED = 'passed-fresh-projection-G-E-K-23'
COUNTS = dict(commands=585, provider_groups=8, source_checks=16, full_APIs=16, selected_APIs=16,
    provider_admissions=16, provider_snapshots=16, core_units=40, source_emissions=32,
    manual_controls=8, core_admissions=40, unit_snapshots=40, Reference_processes=40,
    Reference_observations=115, rust_exports=40, rust_builds=80, native_observations=230)
LIMITS = ('Fresh joint G/E/K diagnostic: original13 and ten separately frozen boundaries. '
          'No old785 receipt is relabeled. No tokenizer, cost, call trace, general host purity, '
          'native theorem, performance, size or whole-agent result. Metadata/Source refusals and tools '
          'remain separate; original-object construction/allocator/native rendering are trusted.')
BOUNDARY_LINES = (
    '| B01 | 4 | empty | original | false / [] |',
    '| B02 | 18446744073709551615 | empty | original | false / [] |',
    '| B03 | 2 | one | ordinary-error-host_order_count | true / [1,0] |',
    '| B04 | 3 | one | ordinary-error-host_order_count | true / [0,0] |',
    '| B05 | 3 | one | ordinary-error-host_index_count | true / [0,0] |',
    '| B06 | 1 | one | queried-index-overflow | false / [] |',
    '| B07 | 1 | one | index-upper, defined below | true / [1,4294967295] |',
    '| B08 | 1 | one | count-overflow | true / [1,1] |',
    '| B09 | 3 | one | count-overflow | false / [] |',
    '| B10 | 2 | one | queried-index-overflow | true / [1,0] |')
INDEX_UPPER = dict(id='index-upper', accessor='host_index_count',
                   replacement_body='  set result 4294967295\n  return ok\n')


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=32)
def frozen(path):
    require(path in FREEZES, 'unknown joint qualification input')
    return r.rt.git_read('show', FREEZES[path] + ':' + path)


def boundaries(text):
    lines = re.findall(r'^\| B[0-9]{2} \|.*$', text, re.M)
    same(lines, list(BOUNDARY_LINES), 'changed exact boundary table')
    require(text.count('`  set result 4294967295\\n  return ok\\n`') == 1, 'changed index-upper body contract')
    rows = []
    for line in lines:
        identity, mode, source, provider, output = [field.strip() for field in line.split('|')[1:-1]]
        flag, words = output.split(' / ')
        rows.append(dict(id=identity, mode=int(mode), input={'empty': 'empty-both', 'one': 'one-ascending-forward'}[source],
            provider_history=None if provider == 'original' else provider.split(',')[0],
            expected=dict(ok={'true': True, 'false': False}[flag], words=decode(words), fault=None)))
    return rows


def contracts():
    f = dict(runtime=r.contracts(), plan=frozen(PLAN), control=frozen(CONTROL))
    f['boundaries'] = boundaries(f['plan'])
    require(len(cases(f)) == 23 and len(units(f)) == 40
            and sum(len(u['rows']) for u in units(f)) == 115, 'changed joint cohort')
    return f


def cases(f): return [*f['runtime']['packet']['cases'], *f['boundaries']]


def groups(f): return list(dict.fromkeys(row['provider_history'] or 'original' for row in cases(f)))


def units(f):
    inputs = unique(f['runtime']['behavior']['cases'], lambda row: row['id'], 'original host input')
    result = []
    for group in groups(f):
        rows = [dict(deepcopy(row), order=deepcopy(inputs[row['input']]['order']), index=deepcopy(inputs[row['input']]['index']))
                for row in cases(f) if (row['provider_history'] or 'original') == group]
        for treatment in ('catalog', 'explicit-prototypes', 'core'):
            for style in (r.rt.STYLES if treatment != 'core' else ('manual',)):
                result.append(dict(id=group + '-' + treatment + '-' + style, group=group,
                    treatment=treatment, style=style, entry='run' if treatment == 'core' else r.rt.SYMBOL,
                    role='hand-authored-core' if treatment == 'core' else 'emitted-source', rows=rows))
    return result


def fixtures(f, relative):
    return [*r.fixtures(f['runtime'], relative), r.c.provider_fixture(INDEX_UPPER, relative)]


def core_path(item):
    return '$RUN_ROOT/' + item['id'] + '/' + ('control.vive' if item['treatment'] == 'core' else 'generated.vive')


def manual_sources(f):
    original = 'import ../../host-ordering/algorithm/provider.vive\n'
    require(f['control'].startswith(original) and f['control'].count(original) == 1, 'changed authored import')
    return [dict(id=item['id'], path=core_path(item), kind='regular-file', mode='0644', role=item['role'],
        text=f['control'].replace(original, 'import ../' + item['group'] + '/provider.vive\n', 1),
        original=dict(path=CONTROL, revision=PIN), import_rebase=dict(before=original,
            after='import ../' + item['group'] + '/provider.vive\n', target='$RUN_ROOT/' + item['group'] + '/provider.vive'))
        for item in units(f) if item['treatment'] == 'core']


def protection(f, relative):
    values = r.protection(f['runtime'], relative)
    values['$VIVE_ROOT/' + CONTROL] = dict(kind='regular-file', canonical='$VIVE_ROOT/' + CONTROL, mode='0644', text=f['control'])
    extra = fixtures(f, relative)[-1]
    values[extra['path']] = dict(kind='regular-file', canonical=extra['path'], mode='0644', text=extra['text'])
    values.update({row['path']: dict(kind='regular-file', canonical=row['path'], mode=row['mode'], text=row['text']) for row in manual_sources(f)})
    return values


def reference_inputs(item):
    return [dict(row, procedure=item['entry']) for row in r.reference_inputs(item)]


def filenames(item):
    return ('control.vive', 'inputs.json', 'generated.rs', 'observer.rs') if item['treatment'] == 'core' else r.FILES


def obligations(report, f):
    tools, result = report['tools'], []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **details):
        argv = interface_command(argv, native=report.get('native_backend') == 'c')
        result.append(dict(label=label, argv=argv, cwd=cwd, kind=kind,
            timeout=300 if kind == 'build' else 30 if kind in ('lean', 'rust-version', 'rust-cfg', 'native') else 180, **details))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    for fixture in fixtures(f, report['artifacts_relative']):
        group, provider = fixture['id'], fixture['path']
        add(group + '-provider-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
        add(group + '-provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', fixture=fixture)
        for treatment in f['runtime']['packet']['treatments']:
            identity = group + '-' + treatment['id']; source = '$RUN_ROOT/sources/' + treatment['id'] + '/source.vive'
            options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
            prefix = [tools['python'], '$VIVE_ROOT/surface/vive']
            add(identity + '-check', [*prefix, 'check', source, *options], 'check')
            add(identity + '-full-api', [*prefix, 'api', source, *options], 'api')
            add(identity + '-selected-api', [*prefix, 'api', source, '--entry', 'run', *options], 'api')
        for item in (u for u in units(f) if u['group'] == group):
            uid, path = item['id'], core_path(item); directory = '$RUN_ROOT/' + uid
            if item['treatment'] != 'core':
                source = '$RUN_ROOT/sources/' + item['treatment'] + '/source.vive'
                add(uid + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run',
                    '--calls', item['style'], '--export-name', item['entry'], '--output', path, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
            add(uid + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path], 'admit', unit=item)
            add(uid + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', path], 'snapshot', unit=item, fixture=fixture)
            add(uid + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', path, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
            add(uid + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', path, item['entry']], 'export', '$VIVE_ROOT/core', unit=item)
            for mode, flags in r.rt.MODES.items():
                binary = directory + '/' + mode + '.bin'
                add(uid + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item)
                for index, row in enumerate(item['rows']):
                    add(uid + '-' + mode + '-' + row['id'], [binary, str(index)], 'native', unit=item, row=row, retire_after=index == len(item['rows']) - 1)
        add(group + '-provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
        add(group + '-provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', fixture=fixture)
    require(len(result) == 585, 'changed joint actor count')
    return result


def check_manual(snapshot, artifact, item, fixture, f):
    same([snapshot['version'], snapshot['entry'], snapshot['sources']], [1, core_path(item),
        [[core_path(item), artifact['core']], [fixture['path'], fixture['text']], ['$VIVE_ROOT/' + r.c.HOST, r.frozen(r.c.HOST)]]], 'wrong manual Core closure')
    interface = snapshot['interface']; procedures = unique(interface['procedures'], lambda p: p['name'], 'manual procedure')
    entry = procedures['run']; same([entry[k] for k in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic control')
    formals = entry['formals']
    same([p['name'] for p in formals], ['mode', 'order', 'index', 'tag', 'payload'], 'manual formal order')
    wanted = [{'kind': 'word'}, {'kind': 'host-record', 'name': 'Order'}, {'kind': 'host-record', 'name': 'Index'}, {'kind': 'word'}, {'kind': 'word'}]
    same([p['ty'] for p in formals], wanted, 'manual types')
    same([[p[k] for k in ('entry', 'ok', 'err')] for p in formals], [[True, True, True]] * 3 + [[False, True, False]] * 2, 'manual occupancy')
    require(all(p.get('valueInput') is True for p in formals[:3]), 'manual retained val inputs')
    require(all(p.get('valueInput') is None or p.get('valueInput') is False for p in formals[3:]), 'manual fresh outputs')
    require(all(p.get(k) is None for p in formals for k in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'manual loan origin')
    remaining = dict(interface, procedures=[p for p in interface['procedures'] if p['name'] != 'run'])
    r.snapshot(dict(version=1, entry=fixture['path'], sources=[[fixture['path'], fixture['text']], ['$VIVE_ROOT/' + r.c.HOST, r.frozen(r.c.HOST)]], interface=remaining), f['runtime'], fixture)
    expected = next(row for row in manual_sources(f) if row['id'] == item['id'])
    same(artifact['core'], expected['text'], 'manual baseline is not exact authored K plus import rebase')


def validate_actor(spec, row, artifact, report, f):
    same(row['timeout'], spec['timeout'], 'wrong retained timeout')
    if spec['kind'] == 'reference':
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed Reference')
        same({k: row[k] for k in ('label', 'argv', 'cwd', 'stderr')}, {**{k: spec[k] for k in ('label', 'argv', 'cwd')}, 'stderr': ''}, 'wrong Reference actor')
        same(row['protected_before'], report['protection'], 'Reference pre-protection'); same(row['protected_after'], report['protection'], 'Reference post-protection')
        same(artifact['inputs'], reference_inputs(spec['unit']), 'changed chosen entry or input tape')
        same(decode(row['stdout']), r.reference_expected(spec['unit']), 'wrong literal Reference outcomes')
        same(artifact['reference'], decode(row['stdout']), 'Reference raw/summary differs')
    elif spec['kind'] == 'snapshot' and spec['unit']['treatment'] == 'core':
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed manual snapshot')
        for key in ('label', 'argv', 'cwd'): same(row[key], spec[key], 'wrong manual snapshot actor')
        same(row['stderr'], '', 'manual snapshot stderr')
        same(row['protected_before'], report['protection'], 'manual pre-protection'); same(row['protected_after'], report['protection'], 'manual post-protection')
        same(decode(row['stdout']), artifact['snapshot'], 'manual snapshot raw/summary')
        check_manual(artifact['snapshot'], artifact, spec['unit'], spec['fixture'], f)
    else: r.validate_actor(spec, row, artifact, report, f['runtime'])
    if spec['kind'] in ('provider', 'snapshot'):
        interface = decode(row['stdout'])['interface']
        r.transport.check_declaration(interface, 'ordering_host', ordering=True)
        historical = next(p for p in interface['procedures'] if p['name'] == 'ordering_host')
        same([p['name'] for p in historical['formals']], ['order', 'index', 'result'], 'historical formal order')
        require(all(p.get(k) is None for p in historical['formals'] for k in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'historical loan origin')


def git_obligations(report):
    source, build = report['source_revision'], report['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], source + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, source, '--', 'core'], ''), (['check-ignore', report['artifacts_relative']], report['artifacts_relative'] + '\n')]
    result += [(['rev-parse', source + ':' + p], report['source_objects'][p] + '\n') for p in DEPENDENCIES]
    result += [(['show', rev + ':' + p], frozen(p)) for p, rev in FREEZES.items()]
    for _ in range(585): result += [head, status, head, status]
    return [*result, head, status]


def validate_report(report, f=None):
    try: return _validate(report, contracts() if f is None else f)
    except (KeyError, TypeError, IndexError, AttributeError, RuntimeError) as error:
        raise ValueError('malformed joint projection qualification: ' + str(error)) from error


def _validate(report, f):
    same(f, contracts(), 'changed immutable joint contracts'); same(report['contracts'], f, 'changed retained contracts')
    same(report['format'], 'projection-catalog-joint-qualification-1', 'wrong receipt format')
    same(report['status'], PASSED, 'incomplete joint gate'); same(report['coverage'], COUNTS, 'wrong cohort counts')
    require(not any(report.get(k) for k in ('error', 'journal_error', 'cleanup_errors')), 'pass retains a failure')
    same(report['limits'], LIMITS, 'overstated scope')
    same(report['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'wrong environment')
    require(all(report[k] is True for k in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'unrun execution')
    same(report['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unexpected initializer')
    same(report['initializers_after'], report['initializers_before'], 'initializer changed')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(report[key]) is str and re.fullmatch('[0-9a-f]{40}', report[key]), 'mutable source/build pin')
        same(r.rt.git_read('rev-parse', '--verify', report[key] + '^{commit}').strip(), report[key], 'unknown actual pin')
    same(r.rt.git_read('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'stale actual Core tools')
    same(sorted(report['source_objects']), sorted(DEPENDENCIES), 'wrong dependencies')
    for path in DEPENDENCIES: same(r.rt.git_read('rev-parse', report['source_revision'] + ':' + path).strip(), report['source_objects'][path], 'wrong source object')
    builder = f['runtime']['packet']['freezes']['fixture_builder']
    same(r.rt.git_read('rev-parse', report['source_revision'] + ':' + builder['path']).strip(), r.rt.git_read('rev-parse', builder['revision'] + ':' + builder['path']).strip(), 'changed fixture builder')
    r.c.artifact_relative(report['artifacts_relative'])
    same(report['freezes'], [dict(path=p, revision=rev) for p, rev in FREEZES.items()], 'wrong immutable input pins')
    same(report['source_files'], r.source_files(f['runtime']), 'changed G/E sources')
    same(report['manual_sources'], manual_sources(f), 'changed K source/import provenance')
    same(report['fixtures'], fixtures(f, report['artifacts_relative']), 'changed diagnostic provider')
    same(report['protection'], protection(f, report['artifacts_relative']), 'wrong complete source protection')
    same(report['protection_after'], report['protection'], 'final source protection changed')
    same(sorted(report['tools']), ['lake', 'python', 'rustc', 'target'], 'wrong tool identity fields')
    require(all(type(v) is str and v.startswith(('/', '$VIVE_ROOT/', '$RUN_ROOT/')) for k, v in report['tools'].items() if k != 'target'), 'unresolved tool path')
    require(type(report['tools']['target']) is str and re.fullmatch('[A-Za-z0-9_.-]+', report['tools']['target']), 'invalid Rust target')
    specs = obligations(report, f)
    commands = unique(report['commands'], lambda row: row['label'], 'joint actor')
    same(list(commands), [row['label'] for row in specs], 'incomplete/reordered actor program')
    artifacts = unique(report['artifacts'], lambda row: row['id'], 'joint artifact')
    same(list(artifacts), [u['id'] for u in units(f)], 'incomplete/reordered units')
    for spec in specs: validate_actor(spec, commands[spec['label']], artifacts[spec['unit']['id']] if 'unit' in spec else None, report, f)
    for group in groups(f): same(decode(commands[group + '-provider-before']['stdout']), decode(commands[group + '-provider-after']['stdout']), 'provider changed during group')
    for item in units(f):
        a = artifacts[item['id']]
        same([a['role'], a['entry']], [item['role'], item['entry']], 'wrong manual/emitted role or entry')
        require('map' not in a if item['treatment'] == 'core' else 'map' in a, 'manual Core cannot claim a Source map')
        same(sorted(a['files']), sorted(filenames(item)), 'wrong artifact inventory')
        for name in filenames(item):
            state = a['files'][name]
            same({k: state[k] for k in ('kind', 'mode', 'canonical')}, dict(kind='regular-file', mode='0644', canonical='$RUN_ROOT/' + item['id'] + '/' + name), 'artifact file identity')
            key = {'control.vive': 'core', 'generated.vive': 'core', 'source-map.json': 'map', 'inputs.json': 'inputs', 'generated.rs': 'rust', 'observer.rs': 'observer'}[name]
            same(decode(state['text']) if name.endswith('.json') else state['text'], a[key], 'raw artifact bytes differ')
    guards = git_obligations(report); same(len(report['git_commands']), len(guards), 'incomplete Git program')
    for i, (row, (argv, stdout)) in enumerate(zip(report['git_commands'], guards)):
        same(row, dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''), 'wrong exact Git guard')
    endings = [(i + 1, s) for i, s in enumerate(specs) if s.get('retire_after')]
    same(len(report['cleanup']), 80, 'missing executable cleanup')
    for row, (count, spec) in zip(report['cleanup'], endings):
        same([row['path'], row['after_label'], row['completed_commands']], [spec['argv'][0], spec['label'], count], 'retirement not immediately after final observation')
        require(row['removed'] is True and row['absent_after'] is True, 'owned executable retained')
        same(row['active_consumers'], [], 'retired active executable')
        require(all(type(row[k]) is int and row[k] >= 0 for k in ('recovered_bytes', 'recovered_allocated_bytes')), 'bad cleanup totals')
    same(report['remaining_outputs'], [], 'owned outputs remain')
    for key in ('recovered_bytes', 'recovered_allocated_bytes'):
        require(type(report[key]) is int and report[key] == sum(row[key] for row in report['cleanup']), 'wrong recovery total')
    return dict(commands=585, groups=8, units=40, Reference=115, native=230, builds=80, cost='not-run')


# Reuse reviewed process, file and crash-journal infrastructure explicitly.
read_exact, capture_failure = r.read_exact, r.capture_failure
journal_api, retirement = r.journal_api, r.retirement


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args(argv)
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from), 'use the full actual Core build revision')
    out = args.artifacts.absolute()
    require(out.resolve() == out and out.is_relative_to(ROOT / '.local/object-model-research')
            and out != ROOT / '.local/object-model-research', 'use a fresh canonical owned ignored directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", format='projection-catalog-joint-qualification-1', status='running', commands=[], git_commands=[],
        artifacts=[], cleanup=[], fixtures=[], source_files=[], manual_sources=[], source_objects={}, freezes=[],
        artifacts_relative=out.relative_to(ROOT).as_posix(), artifacts_verified=False,
        recovered_bytes=0, recovered_allocated_bytes=0, remaining_outputs=[],
        source_execution=False, reference_execution=False, native_execution=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), RUSTUP_AUTO_INSTALL='0'),
        limits=LIMITS)
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}
    owned, artifacts, protected_paths = [], {}, {}
    f, interrupted, result = None, None, 1

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value):
        return decode(norm(json.dumps(value)))
    journal = journal_api.CheckpointJournal(out, report, normalized)
    def save():
        journal.checkpoint(report)
        journal.progress(report)
    def git(*arguments):
        row = dict(label='git-' + str(len(report['git_commands'])),
                   argv=list(map(norm, ['git', *arguments])), cwd='$VIVE_ROOT', outcome='attempted')
        report['git_commands'].append(row); save()
        try:
            process = run_process(['git', *arguments], cwd=ROOT, timeout=30, env=env)
        except BaseException as error:
            capture_failure(row, error, norm); save(); raise
        row.pop('outcome')
        row.update(returncode=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr)); save()
        require(process.returncode == 0 and not process.stderr, 'Git provenance failed: ' + process.stderr)
        return process.stdout
    def initializers():
        return [dict(path=path, present=(ROOT / path).exists() or (ROOT / path).is_symlink()) for path in INITIALIZERS]
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during replay')
        same(git('status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS), '', 'guarded dependency is dirty')
        require(not any(row['present'] for row in initializers()), 'unexpected package initializer')
    def regular_directory(path, names):
        require(stat.S_ISDIR(path.lstat().st_mode) and path.resolve() == path, 'directory changed kind/resolution')
        same(sorted(child.name for child in path.iterdir()), sorted(names), 'directory inventory changed')
    def protected():
        regular_directory(out / 'sources', [row['treatment'] for row in report['source_files']])
        for treatment in report['source_files']:
            regular_directory(out / 'sources' / treatment['treatment'], [row['logical'] for row in treatment['files']])
        for fixture in report['fixtures']:
            regular_directory(out / fixture['id'], ['provider.vive'])
        return normalized({name: dict(kind='regular-file', canonical=str(path.resolve()),
            mode=format(stat.S_IMODE(path.lstat().st_mode), '04o'), text=read_exact(path))
            for name, path in protected_paths.items()})
    def artifact_files(directory):
        regular_directory(directory, filenames(by_id[directory.name]))
        return {name: dict(kind='regular-file', canonical=norm(directory / name),
            mode=format(stat.S_IMODE((directory / name).lstat().st_mode), '04o'),
            text=norm(read_exact(directory / name))) for name in filenames(by_id[directory.name])}
    def write_new(path, text):
        with path.open('x', encoding='utf-8', newline='') as stream:
            stream.write(text)
        path.chmod(0o644)
    def retire(path, label):
        if any(row['path'] == norm(path) for row in report['cleanup']): return
        require(path in owned and path.parent.resolve().is_relative_to(out), 'retirement escaped owned output')
        row = dict(path=norm(path), after_label=label, completed_commands=len(report['commands']),
            active_consumers=retirement.active_consumers(path), removed=False, absent_after=False,
            recovered_bytes=0, recovered_allocated_bytes=0)
        if not row['active_consumers']:
            if path.exists() or path.is_symlink():
                info = path.lstat()
                require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(), 'unexpected owned binary kind/owner')
                row.update(recovered_bytes=info.st_size, recovered_allocated_bytes=info.st_blocks * 512)
                path.unlink()
            row.update(removed=True, absent_after=not path.exists() and not path.is_symlink())
        report['cleanup'].append(row)
        for key in ('recovered_bytes', 'recovered_allocated_bytes'):
            report[key] = sum(value[key] for value in report['cleanup'])
        save()
        require(row['removed'] and row['absent_after'], 'active output retained; qualification stops')
    def cleanup():
        for path in owned:
            if any(row['path'] == norm(path) for row in report['cleanup']): continue
            try: retire(path, 'failure-cleanup')
            except BaseException as error:
                report.setdefault('cleanup_errors', []).append(type(error).__name__ + ': ' + str(error)); save()
        report['remaining_outputs'] = [norm(path) for path in owned if path.exists() or path.is_symlink()]
        save()
    def actor(spec):
        unchanged()
        arguments = [value.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for value in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT))
        item, artifact, directory = spec.get('unit'), None, None
        if item:
            directory = out / item['id']
            if item['id'] not in artifacts:
                require(spec['kind'] == ('admit' if item['treatment'] == 'core' else 'emit'), 'unit began outside admission/emission')
                if item['treatment'] != 'core': directory.mkdir()
                artifact = dict(id=item['id'], role=item['role'], entry=item['entry'])
                if item['treatment'] == 'core': artifact['core'] = norm(read_exact(directory / 'control.vive'))
                artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if spec['kind'] == 'reference':
                artifact['inputs'] = reference_inputs(item)
                write_new(directory / 'inputs.json', json.dumps(artifact['inputs']) + '\n')
                report['source_execution'] = report['reference_execution'] = True
            if spec['kind'] == 'build':
                same(artifact_files(directory), artifact['files'], 'build inputs changed')
                owned.append(Path(arguments[-1]))
            if spec['kind'] == 'native': report['native_execution'] = True
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], timeout=spec['timeout'],
                   outcome='attempted', protected_before=protected())
        same(row['protected_before'], report['protection'], 'protected source changed before actor')
        report['commands'].append(row); save()
        try:
            process = run_process(arguments, cwd=cwd, timeout=spec['timeout'], env=env)
        except BaseException as error:
            capture_failure(row, error, norm)
            try: row['protected_after'] = protected()
            except BaseException as capture_error: row['protected_after_error'] = str(capture_error)
            save(); raise
        row.pop('outcome')
        row.update(returncode=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr)); save()
        try: row['protected_after'] = protected()
        except BaseException as error:
            row['protected_after_error'] = type(error).__name__ + ': ' + str(error); save(); raise
        save()
        same(row['protected_after'], report['protection'], 'actor changed protected sources')
        require(process.returncode == 0 and not process.stderr, spec['label'] + ': ' + process.stderr[-3000:])
        kind = spec['kind']
        if kind == 'emit': artifact.update(core=norm(read_exact(directory / 'generated.vive')),
            map=normalized(decode(read_exact(directory / 'source-map.json'))))
        elif kind == 'snapshot': artifact['snapshot'] = decode(row['stdout'])
        elif kind == 'reference': artifact['reference'] = decode(row['stdout'])
        elif kind == 'export':
            artifact.update(rust=row['stdout'], observer=r.render_observer(item))
            write_new(directory / 'generated.rs', process.stdout)
            write_new(directory / 'observer.rs', artifact['observer'])
            artifact['files'] = artifact_files(directory)
        validate_actor(spec, row, artifact, report, f)
        unchanged(); save()
        if kind == 'native' and spec.get('retire_after'): retire(Path(arguments[0]), spec['label'])
        return row['stdout']

    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        report['initializers_before'] = initializers()
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'Core build resolved elsewhere')
        unchanged()
        same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'actual Core build is stale')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'output is not ignored')
        report['source_objects'] = {path: git('rev-parse', report['source_revision'] + ':' + path).strip() for path in DEPENDENCIES}
        f = contracts(); report['contracts'] = f
        by_id = {item['id']: item for item in units(f)}
        for path, pin in FREEZES.items():
            text = git('show', pin + ':' + path)
            same(text, read_exact(ROOT / path), 'frozen input changed: ' + path)
            report['freezes'].append(dict(path=path, revision=pin))
        for fixture in fixtures(f, report['artifacts_relative']):
            directory = out / fixture['id']; directory.mkdir()
            write_new(directory / 'provider.vive', fixture['text']); report['fixtures'].append(fixture)
            protected_paths[fixture['path']] = directory / 'provider.vive'
        for row in manual_sources(f):
            directory = out / row['id']; directory.mkdir()
            write_new(directory / 'control.vive', row['text']); report['manual_sources'].append(row)
            protected_paths[row['path']] = directory / 'control.vive'
        for treatment in r.source_files(f['runtime']):
            directory = out / 'sources' / treatment['treatment']; directory.mkdir(parents=True)
            for row in treatment['files']:
                path = directory / row['logical']; write_new(path, row['text']); protected_paths[row['canonical']] = path
            report['source_files'].append(treatment)
        protected_paths.update({'$VIVE_ROOT/' + path: ROOT / path for path in (r.c.PROVIDER, r.c.HOST, CONTROL)})
        report['protection'] = protected()
        same(report['protection'], protection(f, report['artifacts_relative']), 'initial protection differs')
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake, args.rustc)]
        require(all(paths), 'required Python/Lake/Rust compiler unavailable')
        python, lake, rustc = [Path(path).absolute() for path in paths]
        report['tools'] = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target='pending')
        specs = obligations(report, f)
        actor(specs[0]); verbose = actor(specs[1])
        targets = [line[6:] for line in verbose.splitlines() if line.startswith('host: ')]
        require(len(targets) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', targets[0]), 'missing unique actual Rust target')
        report['tools']['target'] = targets[0]
        for spec in obligations(report, f)[2:]: actor(spec)
        for artifact in report['artifacts']:
            same(artifact_files(out / artifact['id']), artifact['files'], 'retained files changed at final boundary')
        report['protection_after'] = protected()
        same(report['protection_after'], report['protection'], 'protected source changed at final boundary')
        report['artifacts_verified'] = True
        cleanup(); require(not report.get('cleanup_errors') and not report['remaining_outputs'], 'cleanup incomplete')
        unchanged(); report['initializers_after'] = initializers()
        report.update(coverage=dict(COUNTS), status=PASSED)
        report['validated'] = validate_report(normalized(report), f); save(); result = 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error))
        try: save()
        except BaseException as journal_error: report['journal_error'] = str(journal_error)
        if isinstance(error, (KeyboardInterrupt, SystemExit)): interrupted = error
    finally:
        try: cleanup()
        except BaseException as error:
            result = 1; report.update(status='failed', error='cleanup: ' + type(error).__name__ + ': ' + str(error))
        try:
            validator = (lambda data: validate_report(data, f)) if result == 0 else journal_api.validate_failed_report
            journal.finalize(report, validator)
        except BaseException as error:
            result = 1; report.update(status='failed', journal_error=type(error).__name__ + ': ' + str(error))
            try: journal_api.write_report_exclusive(out / 'report.json', normalized(report), journal_api.validate_failed_report)
            except BaseException: pass
        try: journal.progress(report, force=True)
        except BaseException: pass
        journal.close()
    if interrupted is not None: raise interrupted
    if result:
        print(report.get('error', report.get('journal_error', 'projection replay failed')), file=sys.stderr)
        return 1
    print('PASS: fresh G/E/K23; 115 Reference/230 native; 80 Rust outputs retired. Cost not measured.')
    return 0


if __name__ == '__main__': raise SystemExit(main())
