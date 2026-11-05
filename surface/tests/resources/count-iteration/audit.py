#!/usr/bin/env python3
"""Independent retained R1 audit; never runs Source/Core/Lean/C/native targets.

Live reports are incomplete. Only an already sealed real pass can enter complete
validation/corruption checks. Mutations are local in-memory edits restored in
finally blocks; the original report and artifacts are never written.
"""
import argparse
from collections import Counter
from contextlib import contextmanager
import importlib.util
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[4]
SOURCE = 'df1622d504fb864ca6b897398e3be3e5f260bbe6'
CORE = 'a603557438004418a81ffba1eeaae8262180434d'
HERE = 'surface/tests/resources/count-iteration/'
MODULES = [HERE + 'runtime.py', HERE + 'contract.py', HERE + 'reference.py',
           'surface/tests/cross_layer/processes.py']
NAMESPACES = ['surface', 'surface/tests', 'surface/tests/resources',
              'surface/tests/resources/count-iteration', 'surface/tests/cross_layer']


def require(value, message):
    if not value:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True, allow_nan=False) ==
            json.dumps(expected, sort_keys=True, allow_nan=False), message)


def decode(text):
    def pairs(rows):
        result = {}
        for key, value in rows:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    def unexpected(value):
        raise ValueError('unexpected noninteger JSON number: ' + value)
    return json.loads(text, object_pairs_hook=pairs, parse_float=unexpected, parse_constant=unexpected)


def git(*args):
    # Read-only Git commands only, with no shell, hooks, mutation or target.
    require(args and args[0] in ('show', 'rev-parse', 'diff', 'ls-tree', 'check-ignore'),
            'non-read-only Git request')
    result = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, timeout=30)
    require(result.returncode == 0 and not result.stderr, 'Git source read failed')
    return result.stdout.decode('utf-8')


def pinned_runtime():
    """Refuse current-code substitution; all four files must equal df Git blobs."""
    for base in NAMESPACES:
        path = ROOT / base / '__init__.py'
        require(not path.exists() and not path.is_symlink(), 'namespace initializer appeared')
    objects = {}
    for name in MODULES:
        path = ROOT / name
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o644
                and path.resolve() == path, 'nonregular pinned validation/helper source')
        text = git('show', SOURCE + ':' + name)
        same(path.read_text(), text, 'current validator/helper differs from df Git source: ' + name)
        blob = git('rev-parse', SOURCE + ':' + name).strip()
        require(re.fullmatch('[0-9a-f]{40}', blob) is not None, 'invalid Git blob')
        objects[name] = blob
    name = '_independent_r1_retained_validator'
    spec = importlib.util.spec_from_file_location(name, ROOT / MODULES[0])
    require(spec is not None and spec.loader is not None, 'missing validator loader')
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == ROOT / MODULES[0], 'wrong validator origin')
    h = module.helpers()
    for key, expected in module.HELPER_PATHS.items():
        require(Path(h[key].__file__).resolve() == ROOT / expected, 'wrong helper origin')
    return module, h, objects


def native_literal(row):
    """Reassemble only authored lifecycle/output literals; never simulate client code."""
    if 'observer_extension' in row:
        e = row['observer_extension']
        before, after = e['public_output_sentinels']['before'], e['public_output_sentinels']['after']
        physical = {key: value for key, value in e['physical_liveness'].items() if key != 'live_after_entry'}
        counts = {key: e[key] for key in ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations', 'live')}
        events = row['expected_native']['events']
    elif 'expected_output_sentinels' in row:
        e = row['physical_liveness']
        counts = {key: row['expected_' + key] for key in
                  ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations', 'live')}
        before, after = row['expected_output_sentinels']['before'], row['expected_output_sentinels']['after']
        events = row['expected_events']
        acquired = counts['acquisitions']
        physical = dict(live_before_open=e['initial'], live_after_open=acquired,
            live_at_each_read=[], live_before_close=1 if acquired else None,
            live_after_close=e['final'] if acquired else None,
            read_and_close_use_exact_opened_file=e['close_uses_exact_opened_file'],
            logical_native_token=e['logical_native_token'])
    else:
        before, after = row['public_output_sentinels']['before'], row['public_output_sentinels']['after']
        events = row['expected_events']
        e = row['physical_liveness']
        counts = {key: row[key] for key in ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations')}
        counts['live'] = e['after']
        physical = dict(live_before_open=None, live_after_open=None, live_at_each_read=[],
            live_before_close=None, live_after_close=None,
            read_and_close_use_exact_opened_file=False, logical_native_token=e['token'])
    return dict(ok=row['expected_public']['ok'], words=row['expected_public']['words'],
                outputs_before=before, outputs_after=after, events=events, physical=physical, **counts)


def independent_streams(data, f, runtime):
    """Compare every actual ordinary/public/native answer to literal file data."""
    units = {unit['id']: unit for unit in f['units']}
    commands = {command['label']: command for command in data['commands']}
    require(len(commands) == len(data['commands']), 'duplicate raw actor label')
    counts = Counter()
    for unit in f['units']:
        for row in unit['rows']:
            command = commands[unit['id'] + '-' + row['id'] + '-reference']
            actual = decode(command['stdout'])
            same(actual, dict(inputs=row['inputs'], **row['expected_public']),
                 'independent Reference literal mismatch: ' + command['label'])
            require(command['returncode'] == 0 and command['stderr'] == '', 'Reference process failed')
            counts['Reference'] += 1
            if not actual['ok']:
                require(actual['fault'] is None and actual['words'] == [], 'Source trap became Core Fault')
                counts['Source_traps'] += 1
            for mode in ('O0', 'O2', 'sanitized'):
                command = commands[unit['id'] + '-' + mode + '-' + row['id']]
                same(decode(command['stdout']), native_literal(row),
                     'independent physical/native literal mismatch: ' + command['label'])
                require(command['returncode'] == 0 and command['stderr'] == '', 'native process failed')
                counts['native'] += 1
    for control in f['adapter_controls']['cases']:
        actual = decode(commands['adapter-control-' + control['entry']]['stdout'])
        if control['entry'] == 'retry':
            same(actual, dict(inputs=[], ok=True, words=[11, 7, 22, 33], fault=None),
                 'independent retry control mismatch')
        else:
            same((actual['inputs'], actual['ok'], actual['words']), ([], False, []), 'adapter Fault public shape')
            require(type(actual['fault']) is str and actual['fault'], 'adapter unexpectedly returned ordinary false')
        counts['adapter_Reference'] += 1
    same((counts['Reference'], counts['native'], counts['adapter_Reference']), (300, 900, 3), 'independent output coverage')
    # The published retained validator checks every remaining raw status, exact
    # argv/cwd/stream, snapshot, API, ordered ABI, grant and Git row separately.
    return dict(counts)


def independent_metadata(data, f):
    """Check raw exits, paired APIs and scalar ABI without calling their validator."""
    counts = Counter()
    units = {unit['id']: unit for unit in f['units']}
    apis = {}
    for command in data['commands']:
        kind = command['kind']
        require(command['outcome'] == 'completed' and type(command['returncode']) is int
                and type(command['stdout']) is str and type(command['stderr']) is str,
                'incomplete/nontext raw actor')
        code = 2 if kind == 'refusal' else 1 if kind == 'grant-denial' else 0
        require(command['returncode'] == code, 'unexpected raw exit: ' + command['label'])
        if code:
            require(not command['stdout'] and command['stderr'], 'refusal stream direction changed')
        else:
            require(not command['stderr'], 'successful actor has stderr: ' + command['label'])
        counts[kind] += 1
        if kind in ('api', 'extra-api'):
            value = decode(command['stdout'])
            fingerprint = value['fingerprint']
            body = {key: item for key, item in value.items() if key != 'fingerprint'}
            canonical = json.dumps(body, sort_keys=True, separators=(',', ':')).encode()
            same(fingerprint, hashlib.sha256(canonical).hexdigest(), 'canonical API fingerprint mismatch')
            require(value['profile'] == 'scalar-0', 'unexpected public profile')
            apis[command['label']] = value
        if kind in ('client-snapshot', 'projection-snapshot'):
            unit = next((unit for name, unit in units.items() if command['label'].startswith(name + '-')), None)
            require(unit is not None, 'snapshot has no frozen unit')
            value = decode(command['stdout'])
            exports = [proc for proc in value['interface']['procedures'] if proc['name'] == 'surface_export']
            require(len(exports) == 1, 'nonunique callable export')
            proc = exports[0]
            same([proc[key] for key in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic callable ABI')
            arity, outputs = len(unit['rows'][0]['inputs']), unit['outputs']
            require(len(proc['formals']) == arity + outputs, 'wrong public formal count')
            for offset, formal in enumerate(proc['formals']):
                same(formal['ty'], {'kind': 'word'}, 'nonword public formal')
                occupancy = [formal[key] for key in ('entry', 'ok', 'err')]
                require(all(type(item) is bool for item in occupancy), 'nonboolean occupancy')
                same(occupancy, [True, True, True] if offset < arity else [False, True, False],
                     'wrong public word role/order')
                marker = formal.get('valueInput')
                if offset < arity and unit['style'] == 'inline':
                    require(marker is True, 'missing inline scalar val marker')
                else:
                    require(marker is None or marker is False, 'unexpected shared/output val marker')
                require(all(formal.get(key) is None for key in ('loanFrom', 'loanFromAny', 'pairedFrom')),
                        'unexpected public scalar loan')
    for context in f['contexts']:
        if context['treatment'] != 'while':
            continue
        for suffix in ('full', *dict.fromkeys(row['entry'] for row in context['rows'])):
            while_api = apis[context['id'] + '-api-' + suffix]
            candidate = context['id'].removesuffix('-while') + '-candidate-api-' + suffix
            same(while_api, apis[candidate], 'independent candidate/while API mismatch')
    for treatment in ('candidate', 'while'):
        same(apis['M1-' + treatment + '-api-full'], f['migration']['intended_R1']['API']['full'], 'M1 full API changed')
        same(apis['M1-' + treatment + '-api-run'], f['migration']['intended_R1']['API']['selected_run'], 'M1 selected API changed')
    same((counts['client-snapshot'], counts['projection-snapshot'], counts['grant-denial'], counts['ungranted-export']),
         (36, 300, 64, 4), 'independent snapshot/grant coverage')
    return dict(actors=sum(counts.values()), public_APIs=len(apis), checked_callable_ABIs=336,
                grant_denials=counts['grant-denial'], M1_ungranted_exports=counts['ungranted-export'])


def physical_files(data, report):
    out = report.parent
    require(out.resolve() == out and out == ROOT / data['artifacts_relative'], 'wrong physical report origin')
    for file in data['files']:
        require(file['path'].startswith('$RUN_ROOT/'), 'nonlocal artifact file')
        relative = file['path'][len('$RUN_ROOT/'):]
        path = out / relative
        require(path.is_relative_to(out) and path.resolve() == path, 'artifact path escaped/symlinked')
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o644, 'artifact mode/kind changed')
        expected = file['text'].replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT))
        same(path.read_text(), expected, 'physical artifact differs from retained bytes: ' + relative)
    for row in data['cleanup']:
        require(row['path'].startswith('$RUN_ROOT/'), 'retirement escaped run directory')
        path = out / row['path'][len('$RUN_ROOT/'):]
        require(not path.exists() and not path.is_symlink(), 'owned native binary remains: ' + str(path))
    return dict(retained_files=len(data['files']), cleanup_rows=len(data['cleanup']),
                recovered_bytes=sum(row['bytes'] for row in data['cleanup']),
                recovered_allocated_bytes=sum(row['allocated_bytes'] for row in data['cleanup']))


@contextmanager
def replace(mapping, key, value):
    old = mapping[key]
    mapping[key] = value
    try:
        yield
    finally:
        mapping[key] = old


@contextmanager
def omit(sequence, index):
    old = sequence.pop(index)
    try:
        yield
    finally:
        sequence.insert(index, old)


@contextmanager
def reorder(sequence):
    sequence[0], sequence[1] = sequence[1], sequence[0]
    try:
        yield
    finally:
        sequence[0], sequence[1] = sequence[1], sequence[0]


def corruption_checks(data, f, h, runtime):
    """No full-report copies: mutate one retained field, validate, always restore."""
    rejected = []
    def refuse(label, mutation):
        with mutation:
            try:
                runtime.validate_report(data, f, h)
            except (ValueError, KeyError, IndexError, StopIteration) as error:
                rejected.append(dict(id=label, rejection=type(error).__name__, message=str(error)))
            else:
                raise ValueError('retained validator ACCEPTED corruption: ' + label)
    commands = data['commands']
    native = next(row for row in commands if row['kind'] == 'native' and decode(row['stdout'])['close_attempts'] == 1)
    reference = next(row for row in commands if row['kind'] == 'reference' and decode(row['stdout'])['ok'])
    trap = next(row for row in commands if row['kind'] == 'reference' and not decode(row['stdout'])['ok'])
    refuse('omitted-actor', omit(commands, 0))
    refuse('reordered-actor', reorder(commands))
    refuse('omitted-guard', omit(data['guards'], 0))
    refuse('reordered-guard', reorder(data['guards']))
    answer = decode(reference['stdout']); answer['words'][0] = (answer['words'][0] + 1) % (1 << 64)
    refuse('wrong-public-word', replace(reference, 'stdout', json.dumps(answer)))
    answer = decode(native['stdout']); answer['outputs_before'][0] = 0
    refuse('wrong-caller-sentinel', replace(native, 'stdout', json.dumps(answer)))
    answer = decode(native['stdout']); answer['physical']['read_and_close_use_exact_opened_file'] = False
    refuse('wrong-physical-close-identity', replace(native, 'stdout', json.dumps(answer)))
    answer = decode(trap['stdout']); answer['fault'] = 'unexpected provider Fault'
    refuse('Source-trap-with-Core-Fault', replace(trap, 'stdout', json.dumps(answer)))
    source = next(row for row in data['files'] if row.get('role') == 'Source')
    refuse('offered-source-input-change', replace(source, 'text', source['text'] + '\n# changed input\n'))
    wrapper = next(row for row in data['files'] if row.get('role') == 'provider' and row['path'].endswith('migration/provider/owned/library.vive'))
    refuse('provider-wrapper-change', replace(wrapper, 'text', wrapper['text'] + '\n# changed wrapper\n'))
    projection = data['projections'][0]
    projected = next(row for row in data['files'] if row['path'] == projection['path'])
    refuse('projection-body-change', replace(projected, 'text', projected['text'] + '\n# non-import mutation\n'))
    refuse('projection-retarget', replace(projection, 'replacement', projection['replacement'] + '.wrong'))
    export = next(row for row in commands if row['kind'] == 'export')
    refuse('C-producer-stream-mismatch', replace(export, 'stdout', export['stdout'] + '\n/* changed producer */\n'))
    product = next(row for row in data['files'] if row.get('role') == 'fresh-nativeC-product')
    refuse('C-retained-product-mismatch', replace(product, 'text', product['text'] + '\n/* changed product */\n'))
    refuse('missing-retirement', omit(data['cleanup'], 0))
    refuse('early-retirement-label', replace(data['cleanup'][0], 'after', 'before-first-native-consumer'))
    refuse('fake-Source-revision', replace(data, 'source_revision', '0' * 40))
    refuse('fake-Core-tools-revision', replace(data, 'core_tools_built_from', '0' * 40))
    refuse('fake-Core-source-object', replace(data['source_objects'], 'core', '0' * 40))
    helper = next(iter(data['helper_objects']))
    refuse('fake-helper-object', replace(data['helper_objects'], helper, '0' * 40))
    refuse('fake-frozen-input-blob', replace(data['input_objects'][0], 'blob', '0' * 40))
    refuse('fake-raw-Git-object-resolution', replace(data['git_commands'][2], 'stdout', '0' * 40 + '\n'))
    refuse('wrong-success-process-status', replace(native, 'returncode', 1))
    # Revalidate the restored original, without ever changing its status.
    require(runtime.validate_report(data, f, h) is True, 'restored original failed retained validation')
    return rejected


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, required=True, help='sealed raw report with its original retained physical artifacts')
    parser.add_argument('--skip-corruptions', action='store_true')
    args = parser.parse_args(argv)
    report = args.report.absolute()
    # One report load. A checkpoint with an attempted final actor is incomplete.
    data = decode(report.read_text())
    same((data['source_revision'], data['core_tools_built_from']), (SOURCE, CORE), 'actual campaign pins changed')
    if data['status'] != 'passed-count-resource-R1-75-and-explicit-while':
        print(json.dumps(dict(status='incomplete-no-qualification', actual_status=data['status'],
            actors=len(data['commands']), retirements=len(data['cleanup']), failures=data['failures'])))
        return 3
    runtime, h, validator_objects = pinned_runtime()
    f = runtime.contracts(SOURCE, CORE, data['artifacts_relative'], git=git, h=h)
    streams = independent_streams(data, f, runtime)
    metadata = independent_metadata(data, f)
    physical = physical_files(data, report)
    require(runtime.validate_report(data, f, h) is True, 'strict retained validation failed')
    rejections = [] if args.skip_corruptions else corruption_checks(data, f, h, runtime)
    print(json.dumps(dict(status='independent-retained-audit-complete', source_revision=SOURCE,
        core_tools_built_from=CORE, validator_objects=validator_objects, actors=len(data['commands']),
        Git_operations=len(data['git_commands']), guards=len(data['guards']), independent_literals=streams,
        independent_metadata=metadata, physical=physical, corruptions_rejected=rejections,
        scope='Read-only Git/Python/physical-file audit only; no target rerun or new qualification.',
        limits='Finite literal evidence; no wall-clock cleanup attestation, OS Fault/unwind guarantee, performance or2x claim.')))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
