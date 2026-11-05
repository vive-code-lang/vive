#!/usr/bin/env python3
"""Check eight frozen host target refusals and their protected products.

This runs public Source checking/tool routes, not Source programs or native
exports. The five proposed backend-extension cases remain unqualified. Files,
metadata and transcripts are observations, not authentication of forged tools
or a process-tracing proof that no other executable was invoked.
"""
import argparse
from copy import deepcopy
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
PLAN_PATH = 'surface/tests/host-ordering/targets-plan.json'
SOURCE_PATH = 'surface/tests/host-ordering/source-plan.json'
PROVIDER_PATH = 'core/bench/defradb-ordering/host.vive'
TARGET_FREEZE = 'b545e21a3ea089b83c8bfd95485aac1cc9bb90b1'
SOURCE_FREEZE = '062c7bfb846537c8f4d7c13666584d65e45c7fb6'
FREEZES = {PLAN_PATH: TARGET_FREEZE, SOURCE_PATH: SOURCE_FREEZE, PROVIDER_PATH: SOURCE_FREEZE}
# Leaf dependencies deliberately exclude unrelated untracked gate-plan files.
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
                'surface/tests/cross_layer/processes.py',
                'surface/tests/host-ordering/check_targets.py', PLAN_PATH, SOURCE_PATH)
CASE_MODE = '0750'
SOURCE_MODE = '0640'
PASSED = 'passed-eight-Source-host-target-preservation-controls'
COUNTS = dict(commands=28, provider_admissions=1, provider_snapshots=2,
              source_checks=8, source_apis=8, target_refusals=8,
              reference_observations=0, native_observations=0, rust_builds=0,
              backend_extension_cases=0)
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def decode(text):
    def fields(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=fields)


def unique(rows, key, label):
    require(type(rows) is list, label + ' must be an array')
    result = {}
    for row in rows:
        identity = key(row)
        require(identity not in result, 'duplicate ' + label)
        result[identity] = row
    return result


def git_read(*argv):
    result = run_process(['git', *argv], cwd=ROOT, timeout=30)
    require(result.returncode == 0 and not result.stderr, 'immutable Git evidence is unavailable')
    return result.stdout


@lru_cache(maxsize=3)
def frozen_text(path):
    require(path in FREEZES, 'unreviewed frozen file')
    return git_read('show', FREEZES[path] + ':' + path)


def validate_plan(plan, source_plan):
    same(plan, decode(frozen_text(PLAN_PATH)), 'changed target-preservation contract')
    same(source_plan, decode(frozen_text(SOURCE_PATH)), 'changed earlier Source contract')
    cases = unique(plan['cases'], lambda row: row['id'], 'target case')
    expected = [operation + '-' + state for operation in ('emit-core', 'run', 'build', 'grouped')
                for state in ('existing', 'absent')]
    same(list(cases), expected, 'changed target case identities/order')
    original = next(row for row in source_plan['cases'] if row['id'] == 'unused-two-host-roots')
    same(plan['source']['files'], original['files'], 'changed fixed Source fixture')
    same(plan['source']['provider'], PROVIDER_PATH, 'changed target provider')
    require(plan['backend_extension']['included_in_primary_coverage'] is False,
            'backend leads cannot enter the primary target qualification')
    return cases


def expected_api(source_plan):
    """The authored unused-root contract; no query selects its shape."""
    contract = dict(profile='scalar-0-readonly-host', module='host_unused', domains={},
                    functions={'run': dict(parameters=[['order', {'host': 'Order'}], ['index', {'host': 'Index'}]],
                                           result='Bool', access={'order': 'view', 'index': 'view'})},
                    hosts=deepcopy(source_plan['host_schema']))
    fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return dict(**contract, fingerprint=fingerprint)


def capture_tree(path):
    """Capture bytes, modes, empty directories and links without following links."""
    path = Path(path).absolute()
    rows = []

    def visit(current, relative):
        row = dict(path=relative, resolved=str(current.resolve(strict=False)))
        try:
            info = current.lstat()
        except FileNotFoundError:
            row['kind'] = 'absent'; rows.append(row)
            return
        row['mode'] = format(stat.S_IMODE(info.st_mode), '04o')
        if stat.S_ISLNK(info.st_mode):
            row.update(kind='symlink', target=os.readlink(current))
        elif stat.S_ISREG(info.st_mode):
            row.update(kind='regular-file', hex=current.read_bytes().hex())
        elif stat.S_ISDIR(info.st_mode):
            row['kind'] = 'directory'
        else:
            raise ValueError('unsupported protected file kind: ' + str(current))
        rows.append(row)
        if row['kind'] == 'directory':
            for child in sorted(current.iterdir(), key=lambda item: item.name):
                visit(child, child.name if relative == '.' else relative + '/' + child.name)

    visit(path, '.')
    return sorted(rows, key=lambda row: row['path'])


def expected_tree(case, plan):
    base = '$RUN_ROOT/' + case['id']
    rows = [dict(path='.', resolved=base, kind='directory', mode=CASE_MODE)]
    for path, text in plan['source']['files'].items():
        rows.append(dict(path=path, resolved=base + '/' + path, kind='regular-file', mode=SOURCE_MODE,
                         hex=text.encode('utf-8').hex()))
    for path, state in plan['protected_states'][case['before']].items():
        if state['kind'] != 'absent':
            row = dict(path=path, resolved=base + '/' + path, kind=state['kind'], mode=state['mode'])
            if state['kind'] == 'regular-file':
                row['hex'] = state['utf8'].encode('utf-8').hex()
            rows.append(row)
    return sorted(rows, key=lambda row: row['path'])


def expected_products(case, plan):
    roots = [name for name in plan['protected_states'][case['before']] if '/' not in name]
    tree = expected_tree(case, plan)
    result = {}
    for root in roots:
        rows = []
        for entry in tree:
            if entry['path'] == root or entry['path'].startswith(root + '/'):
                row = deepcopy(entry)
                row['path'] = '.' if row['path'] == root else row['path'][len(root) + 1:]
                rows.append(row)
        result[root] = rows or [dict(path='.', resolved='$RUN_ROOT/' + case['id'] + '/' + root, kind='absent')]
    return result


def target_argv(case, tools):
    base = '$RUN_ROOT/' + case['id']
    provider_options = ['--core-library', '$VIVE_ROOT/' + PROVIDER_PATH, '--core-query', 'compiled', '--lake', tools['lake']]
    prefix = [tools['python'], '$VIVE_ROOT/surface/vive', case['operation'], base + '/source.vive', '--entry', 'run']
    if case['operation'] == 'emit-core-exports':
        return [*prefix, '--output-dir', base + '/products']
    return [*prefix, '--output', base + '/product.keep', '--map', base + '/product.map', *provider_options]


def check_snapshot(snapshot, source_plan):
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'wrong checked snapshot version')
    same(snapshot['entry'], '$VIVE_ROOT/' + PROVIDER_PATH, 'wrong checked provider entry')
    same(snapshot['sources'], [['$VIVE_ROOT/' + PROVIDER_PATH, frozen_text(PROVIDER_PATH)]],
         'changed provider source/order/closure')
    interface = snapshot['interface']
    nominals = unique(interface['nominals'], lambda row: row['name'], 'host declaration')
    same(list(nominals), ['Order', 'Condition', 'Index', 'IndexField'], 'wrong checked host declaration order')
    for wanted in source_plan['host_schema']:
        actual = nominals[wanted['name']]
        require(actual.get('hostView') is True, 'missing exact checked host marker')
        same(actual['fields'], [{'name': row['name'], 'ty': row['type']} for row in wanted['fields']], 'wrong host fields/order/types')
        same({key: actual[key] for key in ('params', 'resource', 'hostOwned', 'anchor', 'constructible')},
             dict(params=[], resource=False, hostOwned=False, anchor=None, constructible=True), 'wrong host availability')
        require(all(actual.get(key) is None for key in ('anchorView', 'anchorField', 'pairedRoots', 'pairedFields')),
                'unexpected host custody dependency')
    procedures = unique(interface['procedures'], lambda row: row['name'], 'provider procedure')
    same(list(procedures), ['ordering_host'], 'wrong provider procedure closure')
    procedure = procedures['ordering_host']
    same([procedure[key] for key in ('params', 'keyParams', 'orderParams')], [[], [], []], 'unexpected generic provider')
    formals = procedure['formals']
    same([row['name'] for row in formals], ['order', 'index', 'result'], 'wrong provider formal order')
    same([{key: row[key] for key in ('ty', 'entry', 'ok', 'err')} for row in formals], [
        dict(ty={'kind': 'host-record', 'name': 'Order'}, entry=True, ok=True, err=True),
        dict(ty={'kind': 'host-record', 'name': 'Index'}, entry=True, ok=True, err=True),
        dict(ty={'kind': 'word'}, entry=False, ok=True, err=True)], 'wrong checked provider ABI')
    require(all(row.get('valueInput') is True for row in formals[:2]), 'host roots lost retained val authority')
    require(all(row.get(key) is None for row in formals for key in ('loanFrom', 'loanFromAny', 'pairedFrom')),
            'unexpected provider loan')


def check_provider_state(rows):
    require(type(rows) is list and len(rows) == 1, 'wrong protected provider closure')
    row = rows[0]
    require(type(row) is dict and set(row) == {'path', 'resolved', 'mode', 'kind', 'hex'}, 'malformed protected provider')
    same({key: row[key] for key in ('path', 'resolved', 'kind', 'hex')},
         dict(path='.', resolved='$VIVE_ROOT/' + PROVIDER_PATH, kind='regular-file',
              hex=frozen_text(PROVIDER_PATH).encode('utf-8').hex()), 'provider protection is not the frozen source')
    require(type(row['mode']) is str and re.fullmatch('[0-7]{4}', row['mode']) is not None, 'missing provider permission mode')


def git_obligations(data):
    revision, build = data['source_revision'], data['core_tools_built_from']
    relative = data['artifacts_relative']
    require(type(relative) is str and Path(relative).as_posix() == relative and not Path(relative).is_absolute() and
            len(Path(relative).parts) > 1 and Path(relative).parts[0] == '.local' and '..' not in Path(relative).parts,
            'invalid isolated artifact location')
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *DEPENDENCIES], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, revision, '--', 'core'], ''), (['check-ignore', relative], relative + '\n')]
    for path in DEPENDENCIES:
        result.append((['rev-parse', revision + ':' + path], data['source_objects'][path] + '\n'))
    for path, freeze in FREEZES.items():
        result.append((['show', freeze + ':' + path], frozen_text(path)))
    for _ in range(28):
        result += [head, status, head, status]
    return [*result, head, status]


def validate_report(data, plan, source_plan):
    """Validate all eight exact outcomes and retained source/product protection."""
    try:
        return _validate_report(data, plan, source_plan)
    except (KeyError, TypeError, IndexError, RuntimeError) as error:
        raise ValueError('malformed host target receipt: ' + str(error)) from error


def _validate_report(data, plan, source_plan):
    cases = validate_plan(plan, source_plan)
    same(data['status'], PASSED, 'not a complete eight-target receipt')
    for key in ('source_runtime_execution', 'reference_execution', 'native_execution', 'backend_extension_execution'):
        require(data[key] is False, 'target receipt overstates execution scope')
    same(data['coverage'], COUNTS, 'target coverage differs')
    same(data['contracts'], dict(plan=plan, source_plan=source_plan), 'changed retained target contracts')
    same(data['freezes'], [{'path': path, 'revision': freeze} for path, freeze in FREEZES.items()], 'changed frozen pins')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable target source/tool revision')
        same(git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown actual source/tool revision')
    same(git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from tool build')
    same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong executed dependency set')
    for path in DEPENDENCIES:
        same(git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'wrong executed dependency identity')
    commands = unique(data['commands'], lambda row: row['label'], 'target actor')
    summaries = unique(data['cases'], lambda row: row['id'], 'target summary')
    same(list(summaries), list(cases), 'missing or extra target cases')
    tools = data['tools']
    require(set(tools) == {'python', 'lake'} and all(type(value) is str and bool(value) for value in tools.values()),
            'missing actual Python/Lake identities')
    check_provider_state(data['provider_state'])
    wanted = []

    def command(label, argv, code=0, case=None, cwd='$VIVE_ROOT'):
        wanted.append(label)
        require(label in commands, 'missing actor: ' + label)
        row = commands[label]
        require(type(row.get('returncode')) is int and row['returncode'] == code and 'outcome' not in row,
                'wrong, interrupted or failed target actor: ' + label)
        require(type(row.get('argv')) is list and bool(row['argv']) and
                all(type(arg) is str for arg in row['argv']) and bool(row['argv'][0]), 'malformed actor arguments')
        same(row['argv'], argv, 'wrong actor arguments: ' + label)
        same(row['cwd'], cwd, 'wrong actor cwd: ' + label)
        require(type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'lost actor streams')
        require(not row['stderr'] if code == 0 else not row['stdout'], 'wrong actor output stream')
        expected = dict(provider=data['provider_state'])
        if case is not None:
            expected.update(case_tree=expected_tree(case, plan), products=expected_products(case, plan))
        same(row['protected_before'], expected, 'actor started with wrong protected state')
        same(row['protected_after'], expected, 'actor changed protected source/product bytes/modes/kinds/targets/tree')
        return row['stdout'] if code == 0 else row['stderr']

    lean = command('lean-version', [tools['lake'], 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    require(lean.startswith('Lean (version '), 'missing Lean identity')
    provider = '$VIVE_ROOT/' + PROVIDER_PATH
    require(command('provider-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider]).startswith('checked '),
            'missing actual provider admission')
    before = decode(command('provider-snapshot-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider]))
    same(before, data['provider_before'], 'raw provider snapshot/summary differs')
    check_snapshot(before, source_plan)
    for identity, case in cases.items():
        summary = summaries[identity]
        same(summary['files'], plan['source']['files'], 'changed frozen Source input')
        base = '$RUN_ROOT/' + identity
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
        checked = decode(command(identity + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', base + '/source.vive', *options], case=case))
        same(checked, dict(status='checked', profile='scalar-0-readonly-host', functions=1, core_admission='not-run'),
             'target precondition was not the authored checked Source')
        same(summary['check'], checked, 'raw Source admission/summary differs')
        api = decode(command(identity + '-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', base + '/source.vive', '--entry', 'run', *options], case=case))
        same(api, expected_api(source_plan), 'wrong Source schema/signature/fingerprint')
        same(summary['api'], api, 'raw selected API/summary differs')
        refused = decode(command(identity + '-refuse', target_argv(case, tools), code=2, case=case))
        same(summary['refusal'], refused, 'raw target refusal/summary differs')
        same(refused['status'], case['expected']['status'], 'wrong target refusal status')
        same(refused['diagnostic']['code'], case['expected']['diagnostic_code'], 'wrong target refusal diagnostic')
        require(type(refused['diagnostic'].get('message')) is str and bool(refused['diagnostic']['message']), 'missing target diagnostic detail')
    after = decode(command('provider-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider]))
    same(after, data['provider_after'], 'raw final provider snapshot differs')
    same(after, before, 'provider changed during target controls')
    same(list(commands), wanted, 'target actor coverage/order differs')
    require(len(commands) == 28, 'wrong total target actor count')
    obligations = git_obligations(data)
    require(len(data['git_commands']) == len(obligations), 'incomplete target source guards')
    for index, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], obligations)):
        require(row.get('label') == 'git-' + str(index) and type(row.get('returncode')) is int and
                row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered Git guard')
        same(row.get('argv'), ['git', *argv], 'wrong source guard arguments')
        same(row.get('cwd'), '$VIVE_ROOT', 'wrong source guard cwd')
        same(row.get('stdout'), stdout, 'wrong source/tool/freeze guard result')
        same(row.get('stderr'), '', 'lost or failed source guard stderr')
    return dict(cases=8, commands=28, provider_admissions=1, snapshots=2, source_checks=8,
                source_apis=8, target_refusals=8, Source_runtime=False, native=False, backend_extension=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use an isolated ignored .local artifact directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], git_commands=[], cases=[], artifacts_relative=out.relative_to(ROOT).as_posix(),
                  source_runtime_execution=False, reference_execution=False, native_execution=False, backend_extension_execution=False,
                  coverage={key: 0 for key in COUNTS},
                  limits='Eight finite Source target/product-preservation controls only. No Source program, Reference observer, native export, '
                         'Rust build or backend-extension case executes. Existing-destination grouped refusal is publication preflight; '
                         'absent grouped refusal is missing provider authority. No process-tracing, lifetime/coherence/purity or cost theorem.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def normalized(value):
        return decode(norm(json.dumps(value)))

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(norm(json.dumps(report, indent=2)) + '\n')
        temporary.replace(out / 'report.json')

    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])), cwd='$VIVE_ROOT')
        try:
            result = run_process(['git', *argv], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['git_commands'].append(row); save()
            raise
        row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))
        report['git_commands'].append(row); save()
        require(result.returncode == 0 and not result.stderr, 'source guard failed: ' + result.stderr)
        return result.stdout

    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during target qualification')
        same(git('status', '--porcelain', '--', *DEPENDENCIES), '', 'guarded target dependency is dirty')

    def protection(case=None):
        state = dict(provider=capture_tree(ROOT / PROVIDER_PATH))
        if case is not None:
            directory = out / case['id']
            state['case_tree'] = capture_tree(directory)
            roots = [name for name in plan['protected_states'][case['before']] if '/' not in name]
            state['products'] = {name: capture_tree(directory / name) for name in roots}
        return normalized(state)

    def command(label, argv, code=0, case=None, cwd=ROOT):
        unchanged()
        row = dict(label=label, argv=list(map(norm, argv)), cwd=norm(cwd), protected_before=protection(case))
        try:
            result = run_process(argv, cwd=cwd, timeout=180)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['commands'].append(row); save()
            try:
                row['protected_after'] = protection(case)
            except BaseException as capture_error:
                row['protected_after_error'] = type(capture_error).__name__ + ': ' + str(capture_error)
            save()
            raise
        row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))
        report['commands'].append(row); save()
        row['protected_after'] = protection(case); save()
        same(row['protected_after'], row['protected_before'], 'actor changed protected files/tree: ' + label)
        require(result.returncode == code, label + ': unexpected exit ' + str(result.returncode) + ' ' + result.stderr[-2000:])
        require(not result.stderr if code == 0 else not result.stdout, label + ': wrong output stream')
        unchanged()
        return result.stdout if code == 0 else result.stderr

    save()
    try:
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'tool pin did not resolve exactly')
        unchanged()
        same(git('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'Core differs from actual tool build')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'artifacts are not ignored')
        report['source_objects'] = {path: git('rev-parse', report['source_revision'] + ':' + path).strip() for path in DEPENDENCIES}
        for path, freeze in FREEZES.items():
            same(git('show', freeze + ':' + path), (ROOT / path).read_text(), 'frozen target input changed: ' + path)
        report['freezes'] = [dict(path=path, revision=freeze) for path, freeze in FREEZES.items()]
        plan, source_plan = decode((ROOT / PLAN_PATH).read_text()), decode((ROOT / SOURCE_PATH).read_text())
        cases = validate_plan(plan, source_plan)
        report['contracts'] = dict(plan=plan, source_plan=source_plan)
        report['provider_state'] = normalized(capture_tree(ROOT / PROVIDER_PATH))
        check_provider_state(report['provider_state'])
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake)]
        require(all(paths), 'Python or pinned Lake is unavailable')
        python, lake = [Path(value).absolute() for value in paths]
        report['tools'] = dict(python=norm(python), lake=norm(lake))
        command('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        provider = ROOT / PROVIDER_PATH
        require(command('provider-admit', [CORE / '.lake/build/bin/vive', 'check', provider]).startswith('checked '), 'provider Core admission failed')
        report['coverage']['provider_admissions'] += 1
        before = normalized(decode(command('provider-snapshot-before', [CORE / '.lake/build/bin/declarations', '--snapshot', provider])))
        report['provider_before'] = before; check_snapshot(before, source_plan)
        report['coverage']['provider_snapshots'] += 1
        for identity, case in cases.items():
            directory = out / identity; directory.mkdir(); directory.chmod(int(CASE_MODE, 8))
            for name, text in plan['source']['files'].items():
                path = directory / name
                require(path.resolve().is_relative_to(directory), 'Source path escaped isolated case')
                path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text); path.chmod(int(SOURCE_MODE, 8))
            for name, state in plan['protected_states'][case['before']].items():
                path = directory / name
                require(path.resolve().is_relative_to(directory), 'product path escaped isolated case')
                if state['kind'] == 'directory':
                    path.mkdir(); path.chmod(int(state['mode'], 8))
                elif state['kind'] == 'regular-file':
                    path.write_text(state['utf8']); path.chmod(int(state['mode'], 8))
            same(normalized(capture_tree(directory)), expected_tree(case, plan), 'wrong initial case tree')
            options = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
            checked = decode(command(identity + '-check', [python, ROOT / 'surface/vive', 'check', directory / 'source.vive', *options], case=case))
            report['coverage']['source_checks'] += 1
            api = decode(command(identity + '-api', [python, ROOT / 'surface/vive', 'api', directory / 'source.vive', '--entry', 'run', *options], case=case))
            same(api, expected_api(source_plan), 'wrong actual Source API/schema/fingerprint')
            report['coverage']['source_apis'] += 1
            argv = target_argv(case, report['tools'])
            argv = [arg.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for arg in argv]
            refused = decode(command(identity + '-refuse', argv, code=2, case=case))
            same(refused['status'], case['expected']['status'], 'wrong actual target refusal status')
            same(refused['diagnostic']['code'], case['expected']['diagnostic_code'], 'wrong actual target refusal code')
            report['cases'].append(dict(id=identity, files=plan['source']['files'], check=checked, api=api, refusal=refused))
            report['coverage']['target_refusals'] += 1
        after = normalized(decode(command('provider-snapshot-after', [CORE / '.lake/build/bin/declarations', '--snapshot', provider])))
        report['provider_after'] = after; same(after, before, 'provider changed during target controls')
        report['coverage']['provider_snapshots'] += 1
        unchanged()
        report['coverage']['commands'] = len(report['commands'])
        report['status'] = PASSED
        report['validated'] = validate_report(normalized(report), plan, source_plan)
        save()
        print('PASS:8 exact Source target refusals/28 actors;protected sources/products preserved;no runtime/build execution')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        print('FAIL:', error, file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
