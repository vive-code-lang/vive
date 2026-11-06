#!/usr/bin/env python3
"""Bounded REAL qualification: four captures and six refusal-composition groups."""
import argparse
import base64
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import types
import subprocess

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
HERE = 'surface/tests/context/focused-delivery/'
BRIDGE = 'surface/tests/context/captured-bridge/'
REFRESH = 'surface/tests/context/installed-refresh/'
REAL = '806630fe046d8da1bbfe7062134ff39ec0039b33'
PRESENTER = 'd0e8b2ae5a714f2f6d75d3985a842d0ca9dc5699'
STORE = '7e179e0dfdd5ab9f8fab12a3b0ca132c2285cf20'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
OLD = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
PACKET = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
PROCESS = '27800c1e6745f940e8da5b67ea48c8da7ce5cefa'
IO = '7326903ae22efde737730e3f5a68f86f0c504d96'
INSTALLATION = 'a57801d2cec8831db44bc567f965162e8f57142f'
ENV = {'LC_ALL': 'C', 'TZ': 'UTC'}
OPEN = ['source/profile authority faults', 'request/W binding faults', 'R01 Source rejection',
        'IO02 causal late FIFO', 'store capacity refusal', 'actual long-frame refusal']


def need(value, message):
    if not value:
        raise RuntimeError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def same(a, b, message):
    if type(a) is bytes or type(b) is bytes:
        need(type(a) is type(b) is bytes and a == b, message)
    elif type(a) is set or type(b) is set:
        need(type(a) is type(b) is set and a == b, message)
    else:
        need(canonical(a) == canonical(b), message)


def decode(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(_):
        raise RuntimeError('non-integer finite JSON')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_float=reject, parse_constant=reject)


def identity(path):
    need(path.resolve(strict=True) == path, 'redirected input')
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode), 'nonregular input')
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]


def source_approval(raw, expected):
    same(blob(raw), expected, 'unapproved Git source object')


def presentation_approval(offered, expected):
    same({name: row['blob'] for name, row in offered.items()}, expected,
         'wrong approved presentation closure')


def binding(request_bytes, request, reply, wire):
    same(decode(request_bytes), request, 'sent-request correspondence changed')
    same(decode(wire), reply, 'reply differs from original wire')


def authority_controls(c):
    """Trusted local offerings only; rejected bytes are never compiled/launched."""
    same(len(c.report['actors']), 0, 'authority controls must precede every worker')
    directory = c.out / 'authority-controls'
    directory.mkdir()
    def reject(label, operation, message):
        try:
            operation()
        except (RuntimeError, ValueError) as error:
            same(str(error), message, 'wrong authority refusal cause')
        else:
            raise RuntimeError('authority fault accepted: ' + label)
        same(len(c.report['actors']), 0, 'authority refusal launched a worker')
        need(not list(c.out.rglob('snapshot.json')), 'authority refusal published a store')
        c.report['controls'].append(dict(group=OPEN[0], label=label, outcome='refused-before-launch',
                                        reason=message, successful_publication=False))
        c.save()
    for name in ('surface.tools.focused_delivery', 'surface.tools.focused_store'):
        row = c.offered[name]
        original = c.source(row['git'], row['path'], row['blob'])
        changed = original + b'\n# trusted changed offering, never executed\n'
        c.retain(directory / (name + '.py.txt'), changed)
        reject(name, lambda: source_approval(changed, row['blob']), 'unapproved Git source object')
    missing_store = {name: row for name, row in c.offered.items() if name != 'surface.tools.focused_store'}
    reject('old-pure-approval-is-insufficient', lambda: presentation_approval(missing_store, c.expected),
           'wrong approved presentation closure')
    altered_profile, altered_bundle = deepcopy(c.profile), deepcopy(c.bundle)
    name = 'surface.compiler.model'
    supplied = next(row for row in altered_bundle['members'] if row['module'] == name)
    changed = base64.b64decode(supplied['source_b64'], validate=True) + b'\n# unapproved consistent model\n'
    supplied['source_b64'] = base64.b64encode(changed).decode('ascii')
    next(row for row in altered_profile['members'] if row['module'] == name)['blob'] = blob(changed)
    c.retain(directory / 'unapproved-profile.json', canonical(altered_profile) + b'\n')
    c.retain(directory / 'unapproved-bundle.json', canonical(altered_bundle) + b'\n')
    reject('consistent-unapproved-profile', lambda: c.recipe.verify_offered_profile(ROOT, altered_profile),
           'external-member-approval')
    c.guard('four-local-authority-controls-before-any-worker')


def refusal_controls(c):
    """No client callbacks: fixed preregistered controls over real admitted captures."""
    captures = c.captured
    original = captures['A04']
    catalogs = {name: ((c.out / (name + '-' + kind) / 'store/snapshot.json').read_bytes(),
                      identity(c.out / (name + '-' + kind) / 'store/snapshot.json'))
                for name, kind in c.anchors}
    def unchanged():
        for name, kind in c.anchors:
            path = c.out / (name + '-' + kind) / 'store/snapshot.json'
            same(path.read_bytes(), catalogs[name][0],
                 'refusal changed existing committed catalog bytes')
            same(identity(path), catalogs[name][1],
                 'refusal changed an existing committed catalog identity')
    def record(group, label, **fields):
        unchanged()
        c.report['controls'].append(dict(group=group, label=label, **fields))
        c.guard('refusal-' + label)
    # These two faults exercise the very binding predicate used by the positive path.
    directory = c.out / 'binding-controls'
    directory.mkdir()
    changed_request = deepcopy(original['request'])
    changed_request['selection']['statement'] += 1
    changed_reply = deepcopy(original['reply'])
    changed_reply['runtime']['filesystem_encoding'] = 'trusted-different-value'
    for label, request, reply, message in [
        ('sent-request-mismatch', changed_request, original['reply'], 'sent-request correspondence changed'),
        ('decoded-reply-mismatch', original['request'], changed_reply, 'reply differs from original wire')]:
        c.report['current_control'] = label
        c.retain(directory / (label + '-offered-request.json'), canonical(request) + b'\n')
        c.retain(directory / (label + '-offered-reply.json'), canonical(reply) + b'\n')
        try:
            binding(original['request_bytes'], request, reply, original['W'])
        except RuntimeError as error:
            same(str(error), message, 'wrong request/W refusal')
        else:
            raise RuntimeError('trusted request/W fault accepted')
        need(not (directory / 'store').exists() and not list(directory.glob('[FR].jsonl')),
             'request/W refusal released a successful view/reference')
        record(OPEN[1], label, outcome='refused-before-prepare-or-publication', reason=message,
               successful_publication=False)
    # A real one-object catalog cannot commit the two required identified objects.
    c.report['current_control'] = 'store-capacity'
    directory = c.out / 'store-capacity'
    directory.mkdir()
    prepared = c.delivery.prepare(deepcopy(original['request']), deepcopy(original['reply']),
                                  original['W'], deepcopy(c.pa['presenter']))
    with c.storage.FileStore(directory / 'store', create=True, max_objects=1) as store:
        before = (directory / 'store/snapshot.json').read_bytes()
        before_identity = identity(directory / 'store/snapshot.json')
        c.retain(directory / 'catalog-before.json', before)
        try:
            c.delivery.publish(prepared, store)
        except c.delivery.DeliveryUnavailable as error:
            same((error.phase, error.reason), ('store', 'store-write'), 'wrong actual capacity refusal')
            failure = c.delivery.failure(error.phase, error.reason)
        else:
            raise RuntimeError('one-object store published W+R')
        same((directory / 'store/snapshot.json').read_bytes(), before, 'capacity refusal changed prior catalog')
        same(identity(directory / 'store/snapshot.json'), before_identity, 'capacity refusal replaced prior catalog')
        same(set(os.listdir(directory / 'store')), {'snapshot.json'}, 'capacity refusal left extra store entries')
    c.retain(directory / 'focused-failure.jsonl', failure)
    # This is a separate explicitly selected path; never substitute it for failure above.
    c.retain(directory / 'explicit-expanded.jsonl', c.delivery.expanded(original['W']))
    need(not (directory / 'F.jsonl').exists() and not (directory / 'R.jsonl').exists(),
         'capacity refusal released success')
    record(OPEN[4], 'actual-one-object-store', outcome='store-write', successful_publication=False)

    def invoke(label, source_path, state_id, installation_id=INSTALLATION, variant=False, overflow=False):
        c.report['current_control'] = label
        directory = c.out / label
        directory.mkdir(exist_ok=True)
        request = dict(schema='internal-captured-bridge-request/1', source=str(source_path),
            provider=str(c.providers['ordinary']), artifact=str(c.artifact), build_record=str(c.record),
            selection=c.old.selection(c.source_oracle, c.states[state_id]['select']))
        request_path = c.retain(directory / 'request.json', canonical(request) + b'\n')
        selected = c.out / 'test-variant' if variant else c.installation
        argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
            str(c.installation / 'captured_loader.py'), str(selected / 'profile.json'),
            str(selected / 'bundle.json'), str(request_path)]
        actor = dict(label=label, argv=argv, cwd=str(ROOT), environment=ENV, outcome='attempted',
                     installation=installation_id)
        c.report['actors'].append(actor)
        c.guard('before-' + label)
        try:
            done = c.process.run_process(argv, cwd=ROOT, env=ENV, timeout=300, binary=True)
        except BaseException as error:
            for channel in ('stdout', 'stderr'):
                c.retain(directory / (channel + '.bin'), getattr(error, channel, b'') or b'')
            actor['outcome'] = type(error).__name__
            c.save()
            raise
        W = done.stdout
        c.retain(directory / 'W.jsonl', W)
        c.retain(directory / 'stderr.bin', done.stderr)
        actor.update(outcome='completed', returncode=done.returncode, stdout_bytes=len(W),
                     stdout_blob=blob(W), stderr_bytes=len(done.stderr))
        c.save()
        need(not done.stderr and 0 < len(W) <= 16384 and W.endswith(b'\n') and W.count(b'\n') == 1,
             'actual refusal process/full-frame prerequisite failed')
        reply = decode(W)
        if overflow:
            same(done.returncode, 2, 'long-path control did not return outer exit2')
            same(W, b'{"status": "unavailable", "reason": "reply-budget"}\n',
                 'long-path control was not exact actual outer-frame refusal')
            same(len(W), 52, 'wrong exact outer refusal byte count')
        else:
            same(done.returncode, 0, 'outer rejection/timeout is not the expected inner result')
            same(sorted(reply), ['configured_members', 'installation', 'loaded_members', 'result', 'runtime', 'status'],
                 'negative worker lost complete outer fields')
            same((reply['status'], reply['installation'], reply['configured_members']),
                 ('ok', installation_id, 38), 'wrong refusal installation')
            same(reply['loaded_members'], sorted(set(reply['loaded_members'])), 'wrong loaded inventory')
            need(set(reply['loaded_members']) <= {row['module'] for row in c.approval['members']}, 'unknown loaded module')
            runtime = reply['runtime']
            same(sorted(runtime), sorted(['implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode',
                'optimize', 'flags', 'xoptions', 'import_paths', 'warnoptions', 'filesystem_encoding']), 'runtime fields changed')
            same([runtime[k] for k in ('implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                 [sys.implementation.name, list(sys.version_info[:3]), 1, 1, 1, sys.flags.optimize], 'wrong refusal runtime')
            same([runtime['flags'][k] for k in ('isolated', 'no_site', 'no_user_site', 'dont_write_bytecode',
                'ignore_environment', 'safe_path', 'optimize')], [1, 1, 1, 1, 1, True, sys.flags.optimize], 'wrong refusal flags')
            same((runtime['xoptions'], runtime['warnoptions']), ({}, []), 'unrequested refusal runtime options')
            need(type(runtime['import_paths']) is list and all(type(p) is str and Path(p).is_absolute()
                 for p in runtime['import_paths']), 'nonisolated refusal paths')
        c.guard('after-' + label)
        return W, reply, request, actor

    def preserve_failure(label, W, reply, actor, outer=False):
        result = reply if outer else reply['result']
        need(result['status'] in ('source-rejected', 'provider-rejected', 'unavailable') and
             not {'facts', 'dependencies', 'receipt'} & set(result), 'refusal leaked partial observation')
        directory = c.out / label
        for mode in ('explicit-expanded', 'explicit-focused'):
            # Actual original upstream failure, not a synthetic presentation error or
            # success fallback; neither path calls prepare, creates a store or emits F/R.
            c.retain(directory / (mode + '-failure.jsonl'), W)
        need(not (directory / 'store').exists() and not (directory / 'F.jsonl').exists() and
             not (directory / 'R.jsonl').exists(), 'upstream failure published a successful result')
        actor.update(validated=True, delivery='original-failure-bytes-preserved-for-both-explicit-modes')

    lines = list(c.literal)
    r01 = next(row for row in c.packet['source_schema_profile_controls'] if row['id'] == 'R01')
    edit = r01['source_edit']
    lines.insert(edit['insert_before_line'] - 1, edit['text'])
    path = c.retain(c.out / 'R01/client.vive', ('\n'.join(lines) + '\n').encode())
    W, reply, _, actor = invoke('R01', path, 'A02')
    result = reply['result']
    same(sorted(result), ['core_admission', 'diagnostic', 'status'], 'Source refusal lost category/leaked facts')
    same((result['status'], result['core_admission']), ('source-rejected', 'not-run'), 'wrong R01 category')
    diagnostic = result['diagnostic']
    need({'code', 'message', 'line', 'column'} <= set(diagnostic) <= {'code', 'message', 'line', 'column', 'source'},
         'wrong Diagnostic.record shape')
    same(diagnostic['code'], 'S_RESOURCE', 'wrong R01 diagnostic')
    need(type(diagnostic['message']) is str and all(type(diagnostic[k]) is int and diagnostic[k] > 0
         for k in ('line', 'column')), 'unlocated R01 diagnostic')
    preserve_failure('R01', W, reply, actor)
    record(OPEN[2], 'R01', outcome='source-rejected/S_RESOURCE', successful_publication=False)

    client = ('\n'.join(c.literal) + '\n').encode()
    path = c.retain(c.late_source, client)
    c.retain(c.out / 'IO02-late-FIFO/source-before.vive', client)
    before = identity(path)
    W, reply, request, actor = invoke('IO02-baseline', path, 'A11')
    result = reply['result']
    same(sorted(result), ['core_admission', 'dependencies', 'facts', 'public_basis', 'query_admission', 'status'],
         'same-path IO02 baseline incomplete')
    same((result['status'], result['query_admission'], result['core_admission'], result['public_basis']),
         ('collected-internal-captured-bridge', 'checked-provider-observations', 'not-run', False), 'bad IO02 baseline')
    c.old.verify_facts(result['facts'], c.states['A11'], c.source_oracle, str(path))
    expected = c.integrity.expected_dependencies(request, c.metadata, c.bundle)
    expected['capture'].update(compiler_revision=c.approval['compiler_revision'],
        member_count=c.approval['member_count'], source_bytes=c.approval['source_bytes'])
    c.integrity.verify_dependencies(result['dependencies'], expected)
    same(identity(path), before, 'IO02 baseline changed Source identity')
    same(path.read_bytes(), client, 'IO02 baseline changed Source bytes')
    actor.update(validated=True, classification='extra same-path IO02 positive; not a new facts state')
    # Test approval was checked before production capture or any actual worker. Only
    # now encode the one-member variant; the approved production profile stays exact.
    fault_profile, fault_bundle = deepcopy(c.profile), deepcopy(c.bundle)
    next(row for row in fault_profile['members'] if row['module'] == c.io.WORKER)['blob'] = c.proposal['test_worker_blob']
    next(row for row in fault_bundle['members'] if row['module'] == c.io.WORKER)['source_b64'] = base64.b64encode(c.fault_worker).decode('ascii')
    changed = [row['module'] for row, old in zip(fault_profile['members'], c.profile['members']) if row != old]
    same(changed, [c.io.WORKER], 'IO02 changed more than the independently approved worker')
    same([row['module'] for row, old in zip(fault_bundle['members'], c.bundle['members']) if row != old],
         [c.io.WORKER], 'IO02 bundle changed more than the approved worker')
    for name, value in [('profile.json', fault_profile), ('bundle.json', fault_bundle)]:
        c.retain(c.out / 'test-variant' / name, canonical(value) + b'\n')
    fault_id = blob(c.recipe.canonical(fault_profile))
    need(fault_id != INSTALLATION, 'fault variant reused production identity')
    c.report['IO02_variant'] = dict(installation=fault_id, test_worker_blob=blob(c.fault_worker),
        test_approval_git=c.args.test_approval_git, source='approved transformed test bytes; not original eff28')
    need(not c.marker.exists(), 'causal hook already used')
    # The sole intentionally replaced input is excluded from regular-file guards;
    # its preserved before bytes and explicit post-FIFO identity are checked below.
    del c.watched[path]
    W, reply, _, actor = invoke('IO02-late-FIFO', path, 'A11', fault_id, variant=True)
    same(reply['result'], dict(status='unavailable', reason='source-changed', core_admission='not-run'),
         'IO02 failed before its exact final freshness cause')
    fifo = c.io.fifo(path)
    same(fifo['mode'], 0o600, 'wrong controlled FIFO mode')
    marker_identity = identity(c.marker)
    marker_raw = c.marker.read_bytes()
    same(identity(c.marker), marker_identity, 'causal marker changed during read')
    c.watched[c.marker] = (marker_raw, marker_identity)
    same(decode(marker_raw), dict(stage='before-second-decode', kind='FIFO', device=fifo['device'], inode=fifo['inode']),
         'missing/wrong completed causal FIFO marker')
    c.retain(c.out / 'IO02-late-FIFO/completed-hook.json', marker_raw)
    c.report['IO02_cause'] = dict(regular_before=before, FIFO_after=fifo, marker=decode(marker_raw),
        late_queries='source-reviewed final-query path; no independent inner-process counter')
    preserve_failure('IO02-late-FIFO', W, reply, actor)
    record(OPEN[3], 'IO02-late-FIFO', outcome='unavailable/source-changed', successful_publication=False)

    directory = c.out / 'long-frame'
    directory.mkdir()
    for index in range(9):
        directory /= 'segment' + str(index) + 'x' * 140
        directory.mkdir()
    path = c.retain(directory / 'client.vive', client)
    W, reply, _, actor = invoke('long-frame', path, 'A04', overflow=True)
    preserve_failure('long-frame', W, reply, actor, outer=True)
    record(OPEN[5], 'actual-long-frame', outcome='outer-exit2/reply-budget/52bytes',
           source_utf8_bytes=len(str(path).encode()), successful_publication=False,
           short_positive='A04-ordinary', limits_override=None)
    same({row['group'] for row in c.report['controls']}, set(OPEN), 'missing preregistered refusal group')
    same(len(c.report['controls']), 10, 'changed bounded local/real refusal control inventory')
    same(len(c.report['actors']), 8, 'not exactly eight actual workers')
    same([row['label'] for row in c.report['actors']],
         ['A04-ordinary', 'A09-ordinary', 'A01-ordinary', 'A11-retained',
          'R01', 'IO02-baseline', 'IO02-late-FIFO', 'long-frame'], 'wrong actual worker plan/order')
    need(all(row.get('validated') is True for row in c.report['actors']), 'partial worker completion')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=('prepare', 'run'))
    for name in ('artifact', 'build-record', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--receiver-approval-git', required=True,
                        help='Trusted Root-selected independent approval commit, never a request field')
    parser.add_argument('--test-approval-git',
                        help='Run only: Root-selected independent fixed-path REAL test approval')
    args = parser.parse_args()
    out = args.output.absolute()
    need(out.resolve() == out and out.is_relative_to(ROOT / '.local') and out != ROOT / '.local',
         'use a canonical owned ignored .local output')
    prepared_files = {}
    if args.phase == 'prepare':
        out.mkdir(mode=0o700)
    else:
        need(out.is_dir() and re.fullmatch('[0-9a-f]{40}', args.test_approval_git or ''),
             'run requires prepared directory and full independent test approval pin')
        prepared_files = decode((out / 'prepared-files.json').read_bytes())
        need(not (out / 'run-started.json').exists(), 'one-shot run already attempted; retain first failure')
        need(not (out / 'installation').exists() and
             not (out / 'test-variant/profile.json').exists() and
             not (out / 'test-variant/bundle.json').exists(),
             'prepared task must contain no production/fault encoded bundle')
        for relative, expected in prepared_files.items():
            path = out / relative
            need(path.is_relative_to(out) and '..' not in Path(relative).parts, 'unsafe prepared path')
            identity(path)
            raw = path.read_bytes()
            same([blob(raw), len(raw)], expected, 'prepared evidence changed')
        with (out / 'run-started.json').open('x') as stream:
            json.dump(dict(source_revision=args.source_revision, test_approval_git=args.test_approval_git), stream)
    report = dict(status='running-REAL-extension', phase=args.phase, contract=REAL, source_revision=args.source_revision,
                  receiver_approval_git=args.receiver_approval_git, python_optimize=sys.flags.optimize,
                  argv=sys.argv, cwd=str(Path.cwd()),
                  actors=[], loaded_objects=[], first_failure=None, guards=[], captures=[],
                  open_REAL_controls=list(OPEN), controls=[], limits='Four original positive captures plus '
                  'same-path IO02 baseline and three actual refused workers; local trusted faults counted separately. '
                  'No public basis/edit authority, '
                  'commit-time freshness, client Core admission, runtime/native/cost result.')
    watched, modules = {}, []
    for relative in prepared_files:
        path = out / relative
        watched[path] = (path.read_bytes(), identity(path))
    stage = 'source-authority'
    def write(path, value):
        path.write_bytes(json.dumps(value, indent=2, sort_keys=True, allow_nan=False).encode() + b'\n')
    def save():
        write(out / 'report.json', report)
    def git(*options):
        done = subprocess.run(['git', *options], cwd=ROOT, capture_output=True, timeout=60)
        need(done.returncode == 0 and not done.stderr, 'Git source read failed')
        return done.stdout
    def retain(path, raw):
        if path.exists() or path.is_symlink():
            relative = path.relative_to(out).as_posix()
            need(args.phase == 'run' and relative in prepared_files, 'evidence overwrite')
            same([blob(raw), len(raw)], prepared_files[relative], 'prepared expected bytes differ')
            same(path.read_bytes(), raw, 'prepared physical bytes differ')
            watched[path] = (raw, identity(path))
            return path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        watched[path] = (raw, identity(path))
        return path
    def source(pin, path, expected=None):
        raw = git('show', pin + ':' + path)
        if expected is not None:
            source_approval(raw, expected)
        saved = out / 'used-source' / pin / path
        if saved not in watched:
            retain(saved, raw)
        else:
            same(watched[saved][0], raw, 'prepared retained source differs from addressed Git object')
        return raw
    def guard(label):
        same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        same(git('status', '--porcelain', '--untracked-files=normal'), b'', 'dirty producing checkout')
        for path, (raw, info) in watched.items():
            same(identity(path), info, 'bound input identity changed')
            same(path.read_bytes(), raw, 'bound input bytes changed')
        report['guards'].append(label)
        save()
    def load(name, pin, path, expected=None):
        need(name not in sys.modules, 'module already loaded: ' + name)
        original = source(pin, path, expected)
        code = original
        module = types.ModuleType(name)
        module.__file__ = str(out / 'used-source' / pin / path)
        sys.modules[name] = module
        modules.append(name)
        exec(compile(code, 'git:' + pin + ':' + path, 'exec', dont_inherit=True,
                     optimize=sys.flags.optimize), module.__dict__)
        report['loaded_objects'].append(dict(module=name, git=pin, path=path,
            approved_blob=blob(original), executed_blob=blob(code), bytes=len(code)))
        return module
    save()
    try:
        need(re.fullmatch('[0-9a-f]{40}', args.source_revision) and
             re.fullmatch('[0-9a-f]{40}', args.receiver_approval_git), 'full trusted Git pins required')
        need(Path(__file__).resolve() == ROOT / HERE / 'check.py', 'promote/commit reviewed driver first')
        same(git('check-ignore', str(out.relative_to(ROOT))).strip(),
             str(out.relative_to(ROOT)).encode(), 'output must be ignored')
        guard('initial')
        # Root independently selects this approval commit after source freeze. It is not
        # accepted from a worker request or derived from an offered installation manifest.
        approved = decode(source(args.receiver_approval_git, HERE + 'receiver-approval.json'))
        same(approved['schema'], 'focused-real-receiver-source-approval/0', 'wrong receiver approval schema')
        same(approved['contract_revision'], REAL, 'wrong independently frozen composition contract')
        row = approved['receiver']
        same(row['path'], HERE + 'check.py', 'wrong approved receiver path')
        raw = source(row['git'], row['path'], row['blob'])
        same(len(raw), row['bytes'], 'wrong approved receiver byte count')
        same(Path(__file__).read_bytes(), raw, 'running receiver differs from separate Root approval')
        same(git('show', args.source_revision + ':' + row['path']), raw, 'receiver is not Git-bound')
        watched[Path(__file__).resolve()] = (raw, identity(Path(__file__).resolve()))
        report['receiver_approval'] = approved
        retain(out / 'REAL.md', source(REAL, HERE + 'REAL.md'))
        pa = decode(source(PRESENTER, HERE + 'presenter-approval.json',
                           '79917034dd7d60e2fb531b340efd4c9283f8649e'))
        sa = decode(source(STORE, HERE + 'store-approval.json'))
        same(pa['schema'], 'focused-presenter-source-approval/0', 'wrong presenter approval')
        same(sa['schema'], 'focused-store-source-approval/0', 'wrong store approval')
        same(sa['dependency_approval'], dict(git=PRESENTER, path=HERE + 'presenter-approval.json'),
             'store lacks exact presenter dependency approval')
        expected = {'surface.tools.custody_format': '96b86103cce856ae6860ed24e6e19d398914dcd2',
                    'surface.tools.focused_delivery': 'be91851cc95742f6e287311d668905ac38666c84',
                    'surface.tools.focused_store': '754087fc35190a05348d809ad4ab9d8035a57fbf'}
        offered = {r['path'][:-3].replace('/', '.'): r for r in [*pa['modules'], sa['module']]}
        presentation_approval(offered, expected)
        need(not any(n == 'surface' or n.startswith('surface.') for n in sys.modules),
             'mutable Surface module already imported')
        for name in ('surface', 'surface.tools'):
            module = types.ModuleType(name)
            module.__path__ = []
            sys.modules[name] = module
            modules.append(name)
            if '.' in name:
                sys.modules['surface'].tools = module
        loaded = {}
        for name in expected:
            row = offered[name]
            raw = source(row['git'], row['path'], row['blob'])
            same(len(raw), row['bytes'], 'presentation source size differs')
            loaded[name] = load(name, row['git'], row['path'], row['blob'])
            setattr(sys.modules['surface.tools'], name.rsplit('.', 1)[1], loaded[name])
        codec, delivery, storage = [loaded[n] for n in expected]
        recipe = load('_focused_recipe', PRODUCER, REFRESH + 'installation.py',
                      'c19b20325e177cc27f5d18b14091d72db56a34dd')
        same(recipe.APPROVAL_GIT, APPROVAL, 'producer does not select fixed external worker approval')
        approval, profile, approval_raw = recipe.approved(ROOT)
        io = load('_focused_io_recipe', IO, REFRESH + 'io.py', 'e72541607a612c6004cfd0ef0cd2abd0e7bd3588')
        worker_row = next(row for row in approval['members'] if row['module'] == io.WORKER)
        base_worker = source(worker_row['git'], worker_row['physical'], io.BASE_WORKER)
        boundary = io.BOUNDARY.encode()
        need(base_worker.count(boundary) == 1, 'ambiguous old IO02 before-second-decode boundary')
        late_source, marker = out / 'IO02-late-FIFO/client.vive', out / 'IO02-late-FIFO/fifo-hook.json'
        insertion = io.hook(late_source, marker)
        fault_worker = base_worker.replace(boundary, insertion + boundary, 1)
        proposal = dict(schema='focused-real-test-approval/0', contract_revision=REAL,
            receiver_blob=blob(Path(__file__).read_bytes()), receiver_git=approved['receiver']['git'],
            controls=list(OPEN), production_approval_git=APPROVAL, production_installation=INSTALLATION,
            io_recipe_git=IO, io_recipe_blob='e72541607a612c6004cfd0ef0cd2abd0e7bd3588',
            base_worker_blob=io.BASE_WORKER, test_worker_blob=blob(fault_worker), test_worker_bytes=len(fault_worker),
            boundary=io.BOUNDARY, insertion_blob=blob(insertion), source=str(late_source), marker=str(marker),
            python_optimize=sys.flags.optimize, output=str(out),
            trust='Independent Root test approval only; no production waiver or request callback')
        retain(out / 'test-variant/worker.py', fault_worker)
        retain(out / 'test-variant/insertion.py.txt', insertion)
        retain(out / 'proposed-test-approval.json', canonical(proposal) + b'\n')
        if args.phase == 'prepare':
            report.update(status='prepared-awaiting-independent-test-approval', worker_actors=0,
                          queries=0, test_bundle_encoded=False, proposed_test=proposal)
            guard('prepared-zero-workers-no-fault-bundle')
            write(out / 'prepare-report.json', report)
            watched[out / 'prepare-report.json'] = ((out / 'prepare-report.json').read_bytes(),
                                                    identity(out / 'prepare-report.json'))
            inventory = {path.relative_to(out).as_posix(): [blob(raw), len(raw)]
                         for path, (raw, _) in watched.items() if path.is_relative_to(out)}
            write(out / 'prepared-files.json', inventory)
            return 0
        external_raw = source(args.test_approval_git, HERE + 'test-approval.json')
        same(decode(external_raw), proposal, 'independent Root test approval differs from exact proposal')
        retain(out / 'external-test-approval.json', external_raw)
        report['test_approval_git'] = args.test_approval_git
        report['test_approval'] = proposal
        installation, metadata = recipe.capture(ROOT, out)
        same((installation / 'approval.json').read_bytes(), approval_raw, 'offered worker approval differs')
        actual_profile = decode((installation / 'profile.json').read_bytes())
        recipe.verify_offered_profile(ROOT, actual_profile)
        same(actual_profile, profile, 'worker profile differs from external approval')
        same(metadata['installation'], INSTALLATION, 'wrong approved38 installation')
        bundle = decode((installation / 'bundle.json').read_bytes())
        same([r['module'] for r in bundle['members']], [r['module'] for r in approval['members']],
             'wrong complete captured member inventory')
        for supplied, approved_row in zip(bundle['members'], approval['members']):
            raw = base64.b64decode(supplied['source_b64'], validate=True)
            same((blob(raw), len(raw)), (approved_row['blob'], approved_row['bytes']), 'wrong captured member')
        bootstrap = approval['bootstrap']
        same(blob((installation / 'captured_loader.py').read_bytes()), bootstrap['blob'], 'wrong bootstrap')
        for path in installation.iterdir():
            watched[path] = (path.read_bytes(), identity(path))
        report.update(installation=metadata, presenter_approval=pa, store_approval=sa)
        # Historical receiver imports use bare helper names. Bind those exact Git
        # sources temporarily; never add a checkout directory to sys.path.
        for name, path, expected_blob in [
            ('installation', BRIDGE + 'installation.py', 'acf3529cd917c72879995d9fe8833c22206d101e'),
            ('integrity', BRIDGE + 'integrity.py', 'ed923f92c103f19643a0d3a0dd351e00a614a499'),
            ('check', BRIDGE + 'check.py', 'b2fd7ff420257aaaebe1c5de85872fa0126225d2')]:
            load(name, OLD, path, expected_blob)
        integrity, old = sys.modules['integrity'], sys.modules['check']
        process_path = 'surface/tests/cross_layer/processes.py'
        process = load('_focused_process', PROCESS, process_path,
                       '068764492394d721521cdf14211d2a74af07c828')
        packet = decode(source(PACKET, REFRESH + 'cases.json'))
        inputs = packet['literal_inputs']
        def oracle(key):
            row = inputs[key]
            return decode(source(row['git'], row['path'], row['blob']))
        source_oracle, bridge_oracle = oracle('source_oracle'), oracle('bridge_oracle')
        states = {r['id']: r for r in bridge_oracle['source_oracle']['expected_states']}
        literal = source_oracle['fixtures']['client.vive']
        same(len(literal), 53, 'wrong original Source53')
        providers = {}
        for kind in ('ordinary', 'retained'):
            row = inputs[kind]
            raw = source(inputs['providers_git'], row['path'], row['blob'])
            providers[kind] = retain(out / 'providers' / (kind + '.vive'), raw)
        artifact, record = args.artifact.absolute(), args.build_record.absolute()
        for path, expected_blob in [(artifact, inputs['artifact']['blob']),
                                    (record, inputs['artifact']['build_record_blob'])]:
            info = identity(path)
            raw = path.read_bytes()
            same(blob(raw), expected_blob, 'wrong historical approved query input')
            watched[path] = (raw, info)
        same(len(watched[artifact][0]), inputs['artifact']['bytes'], 'wrong historical ELF size')
        retain(out / 'build-record.json', watched[record][0])
        captured = {}
        anchors = [('A04', 'ordinary'), ('A09', 'ordinary'), ('A01', 'ordinary'), ('A11', 'retained')]
        authority_controls(types.SimpleNamespace(**locals()))
        for state_id, kind in anchors:
            stage = state_id + '-' + kind
            directory = out / stage
            directory.mkdir()
            source_path = retain(directory / 'client.vive', ('\n'.join(literal) + '\n').encode())
            request = dict(schema='internal-captured-bridge-request/1', source=str(source_path),
                provider=str(providers[kind]), artifact=str(artifact), build_record=str(record),
                selection=old.selection(source_oracle, states[state_id]['select']))
            request_bytes = canonical(request) + b'\n'
            request_path = retain(directory / 'request.json', request_bytes)
            expected_dependencies = integrity.expected_dependencies(request, metadata, bundle, kind == 'retained')
            expected_dependencies['capture'].update(compiler_revision=approval['compiler_revision'],
                member_count=approval['member_count'], source_bytes=approval['source_bytes'])
            argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                    str(installation / 'captured_loader.py'), str(installation / 'profile.json'),
                    str(installation / 'bundle.json'), str(request_path)]
            actor = dict(label=stage, argv=argv, cwd=str(ROOT), environment=ENV, outcome='attempted')
            report['actors'].append(actor)
            guard('before-' + stage)
            try:
                result = process.run_process(argv, cwd=ROOT, env=ENV, timeout=300, binary=True)
            except BaseException as error:
                for channel in ('stdout', 'stderr'):
                    raw = getattr(error, channel, b'') or b''
                    retain(directory / (channel + '.bin'), raw if type(raw) is bytes else raw.encode())
                actor.update(outcome=type(error).__name__)
                save()
                raise
            W, stderr = result.stdout, result.stderr
            retain(directory / 'W.jsonl', W)
            retain(directory / 'stderr.bin', stderr)
            actor.update(outcome='completed', returncode=result.returncode, stdout_bytes=len(W),
                         stdout_blob=blob(W), stderr_bytes=len(stderr))
            save()
            need(result.returncode == 0 and not stderr and 0 < len(W) <= 16384 and
                 W.endswith(b'\n') and W.count(b'\n') == 1, 'worker process/full outer frame failed')
            same(request_path.read_bytes(), request_bytes, 'sent request changed')
            same(decode(request_bytes), request, 'validated request correspondence changed')
            reply = decode(W)
            same(sorted(reply), ['configured_members', 'installation', 'loaded_members', 'result', 'runtime', 'status'],
                 'incomplete/unexpected full outer schema')
            same((reply['status'], reply['installation'], reply['configured_members']),
                 ('ok', INSTALLATION, 38), 'wrong actual approved worker')
            members = [r['module'] for r in approval['members']]
            need(type(reply['loaded_members']) is list and
                 all(type(n) is str and n in members for n in reply['loaded_members']), 'unknown loaded member')
            same(reply['loaded_members'], sorted(set(reply['loaded_members'])), 'duplicate/unordered loaded inventory')
            runtime = reply['runtime']
            same(sorted(runtime), sorted(['implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode',
                'optimize', 'flags', 'xoptions', 'import_paths', 'warnoptions', 'filesystem_encoding']), 'runtime keys changed')
            same([runtime[k] for k in ('implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                 [sys.implementation.name, list(sys.version_info[:3]), 1, 1, 1, sys.flags.optimize], 'wrong isolated runtime')
            same([runtime['flags'][k] for k in ('isolated', 'no_site', 'no_user_site', 'dont_write_bytecode',
                'ignore_environment', 'safe_path', 'optimize')], [1, 1, 1, 1, 1, True, sys.flags.optimize], 'wrong runtime flags')
            same((runtime['xoptions'], runtime['warnoptions']), ({}, []), 'unrequested startup options')
            need(type(runtime['import_paths']) is list and all(type(p) is str and Path(p).is_absolute()
                 for p in runtime['import_paths']), 'nonisolated runtime paths')
            observed = reply['result']
            same(sorted(observed), ['core_admission', 'dependencies', 'facts', 'public_basis', 'query_admission', 'status'],
                 'partial/unexpected full bridge result')
            same((observed['status'], observed['query_admission'], observed['core_admission'], observed['public_basis']),
                 ('collected-internal-captured-bridge', 'checked-provider-observations', 'not-run', False), 'wrong observation status')
            old.verify_facts(observed['facts'], states[state_id], source_oracle, str(source_path))
            integrity.verify_dependencies(observed['dependencies'], expected_dependencies)
            binding(request_bytes, request, reply, W)
            guard('admitted-' + stage)
            expanded = delivery.expanded(W)
            same(expanded, W, 'expanded changed original bytes')
            retain(directory / 'expanded.jsonl', expanded)
            prepared = delivery.prepare(deepcopy(request), deepcopy(reply), W, deepcopy(pa['presenter']))
            same(codec.decode(decode(prepared.focus)['facts']), observed['facts'], 'focused lost full original facts')
            with storage.FileStore(directory / 'store', create=True) as store:
                retain(directory / 'catalog-before.json', (directory / 'store/snapshot.json').read_bytes())
                focused = delivery.publish(prepared, store)
                publication = dict(status=store.durability_status, confirmed=store.durability_confirmed,
                                   error=store.durability_error, cleanup_error=store.cleanup_error)
                retain(directory / 'catalog-after.json', (directory / 'store/snapshot.json').read_bytes())
            retain(directory / 'F.jsonl', focused)
            retain(directory / 'R.jsonl', prepared.receipt)
            body = decode(prepared.receipt)
            same(body['request'], request, 'receipt lost original exact validated request')
            same(body['reply'], reply, 'receipt lost full original reply')
            with storage.FileStore(directory / 'store') as reopened:
                same(delivery.lookup(prepared.reference, reopened), prepared.receipt, 'reopened receipt differs')
                same(delivery.original(body['original_wire'], reopened), W, 'reopened original wire differs')
                reopen = dict(status=reopened.durability_status, confirmed=reopened.durability_confirmed)
            report['captures'].append(dict(state=state_id, provider=kind, request_blob=blob(request_bytes),
                W_blob=blob(W), F_blob=blob(focused), R_blob=blob(prepared.receipt), reference=prepared.reference,
                publication=publication, reopen=reopen, presentation_paths=['explicit-expanded', 'explicit-focused']))
            actor['validated'] = True
            captured[state_id] = dict(request=deepcopy(request), request_bytes=request_bytes,
                                      reply=deepcopy(reply), W=W)
            guard('delivered-' + stage)
        same(len(report['actors']), 4, 'not exactly four actual worker captures')
        same(len(report['captures']), 4, 'incomplete four-anchor slice')
        refusal_controls(types.SimpleNamespace(**locals()))
        report.update(status='passed-bounded-REAL-composition', real_gate='complete-at-frozen-bounded-scope',
                      original_positive_captures=4, additional_IO02_same_path_positives=1,
                      worker_actors=8, refused_worker_actors=3, local_trusted_data_faults=6,
                      actual_store_capacity_refusals=1, refusal_controls_total=10,
                      presentation_paths=8, positive_checked_queries_worker_reported=10,
                      open_REAL_controls=[])
        guard('final')
    except BaseException as error:
        report.update(status='failed-REAL-extension', first_failure=dict(
            stage=report.get('current_control', stage), type=type(error).__name__, message=str(error)))
        try:
            guard('failure-final')
        except BaseException as guard_error:
            report['final_guard_error'] = dict(type=type(guard_error).__name__, message=str(guard_error))
        save()
        raise
    finally:
        for name in reversed(modules):
            sys.modules.pop(name, None)
        save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
