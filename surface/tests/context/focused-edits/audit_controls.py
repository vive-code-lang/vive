#!/usr/bin/env python3
"""Thirteen frozen saved-receipt faults, each after an exact-copy positive."""
import argparse
from copy import deepcopy
import gc
import gzip
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
HERE = 'surface/tests/context/focused-edits/'
PUBLIC = HERE + 'audit_controls.py'
AUDIT = 'c15eba2ba13f2f9a5f3e49eeb211fbc3c502d02c'
AUDIT_BLOB = '9e4a300272e14b92ab3e8791a7e9b2671b2f0515'
PLAN_BLOB = 'fdf3cd50e16b0c88f6ec4919d8f029017710b5e5'
PROCESS = '27800c1e6745f940e8da5b67ea48c8da7ce5cefa'
PROCESS_BLOB = '068764492394d721521cdf14211d2a74af07c828'
PRODUCER = 'bc47d6de5849b16c0bd3bdfdb6d664113cb440a1'
PASSED = 'passed-offline-focused-edited-runtime-receipt'
MAX_FILES, MAX_BYTES = 4096, 192 * 1024 * 1024
ENV = dict(PATH=os.defpath, LC_ALL='C.UTF-8', TZ='UTC')
# Selected from the reviewed reader predicates before any corruption execution.
CAUSES = {
    'AC01': 'observations omitted/relabelled/filled from other outputs',
    'AC02': 'full REPORT/result/sentinels/events/custody/FILE/token differs',
    'AC03': 'full REPORT/result/sentinels/events/custody/FILE/token differs',
    'AC04': 'full REPORT/result/sentinels/events/custody/FILE/token differs',
    'AC05': 'full REPORT/result/sentinels/events/custody/FILE/token differs',
    'AC06': 'full snapshot/ordered closure/val/private Reader differs',
    'AC07': 'full snapshot/ordered closure/val/private Reader differs',
    'AC08': 'historical ELF bytes/blob pairs differ from independently committed build summary',
    'AC09': 'offered actor plan differs from independent reconstruction',
    'AC10': 'Reference result/Trap/Fault differs from literals',
    'AC11': 'frozen materialized source/provider/helper differs',
    'AC12': 'unretained/remaining/missing physical artifact',
    'AC13': 'full snapshot/ordered closure/val/private Reader differs',
}


def need(value, message):
    if not value:
        raise ValueError(message)


def same(a, b, message):
    def equal(x, y):
        if type(x) is not type(y):
            return False
        if isinstance(x, dict):
            return x.keys() == y.keys() and all(equal(x[k], y[k]) for k in x)
        if isinstance(x, (list, tuple)):
            return len(x) == len(y) and all(equal(v, w) for v, w in zip(x, y))
        return x == y
    need(equal(a, b), message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'


def decode(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def floating(text):
        result = float(text)
        need(math.isfinite(result), 'nonfinite report metadata')
        return result
    def bad(_):
        raise ValueError('nonfinite JSON constant')
    return json.loads(raw, object_pairs_hook=pairs, parse_float=floating, parse_constant=bad)


def info(s):
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns, stat.S_IMODE(s.st_mode)]


def stream(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'redirected input file')
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOFOLLOW)
    handle = os.fdopen(fd, 'rb')
    before = os.fstat(handle.fileno())
    if not stat.S_ISREG(before.st_mode) or before.st_size > MAX_BYTES:
        handle.close()
        raise ValueError('nonregular/oversized evidence file')
    return handle, before


def raw(path):
    handle, before = stream(path)
    with handle:
        result = handle.read(MAX_BYTES + 1)
        same(info(os.fstat(handle.fileno())), info(before), 'evidence changed during read')
    need(len(result) == before.st_size, 'evidence size changed')
    return result


def inventory(root):
    need(root.resolve(strict=True) == root and stat.S_ISDIR(root.lstat().st_mode), 'canonical corpus required')
    result, total = [], 0
    for parent, directories, files in os.walk(root, followlinks=False):
        for name in directories:
            need(stat.S_ISDIR((Path(parent) / name).lstat().st_mode), 'redirected corpus directory')
        for name in files:
            path = Path(parent) / name
            handle, before = stream(path)
            hashed = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
            count = 0
            with handle:
                for chunk in iter(lambda: handle.read(1024 * 1024), b''):
                    count += len(chunk)
                    hashed.update(chunk)
                same(info(os.fstat(handle.fileno())), info(before), 'corpus file changed while hashing')
            same(count, before.st_size, 'corpus size changed')
            total += count
            result.append(dict(path=path.relative_to(root).as_posix(), bytes=count,
                               blob=hashed.hexdigest(), mode=stat.S_IMODE(before.st_mode)))
            need(len(result) <= MAX_FILES and total <= MAX_BYTES, 'bounded corpus exceeds control budget')
    need(result, 'empty corpus')
    return sorted(result, key=lambda row: row['path'])


def member(root, label):
    need(label.startswith('$RUN_ROOT/'), 'mutation path is not a run member')
    relative = PurePosixPath(label[len('$RUN_ROOT/'):])
    need(not relative.is_absolute() and '..' not in relative.parts, 'unsafe mutation path')
    path = root / str(relative)
    need(path.resolve() == path and path.is_relative_to(root), 'mutation path escapes owned copy')
    return path


def mutate(corpus, control, evidence, origin):
    """Exactly one declared semantic fault; duplicated stream/ledger repairs are mechanical."""
    data = decode(raw(corpus / 'report.json'))
    old_out = origin / data['artifacts_relative']
    need(old_out.is_relative_to(origin / '.local') and '..' not in old_out.parts, 'unsafe original basis')
    changes = []
    def norm(text):
        return text.replace(str(old_out), '$RUN_ROOT').replace(str(origin), '$VIVE_ROOT')
    def change(path, after, create=False):
        need(path.is_relative_to(corpus) and path.resolve() == path, 'change escapes owned copy')
        need(all(row['path'] != path.relative_to(corpus).as_posix() for row in changes), 'same physical file changed twice')
        before = None if create else raw(path)
        need((create and not path.exists() and not path.is_symlink()) or (not create and before != after), 'empty/unsafe mutation')
        row = dict(path=path.relative_to(corpus).as_posix(), before=None, after=None)
        for label, value in [('before', before), ('after', after)]:
            if value is None:
                continue
            filename = str(len(changes)).zfill(2) + '.' + label + '.gz'
            with (evidence / filename).open('xb') as target:
                with gzip.GzipFile(fileobj=target, mode='wb', mtime=0) as compressed:
                    compressed.write(value)
            row[label] = dict(bytes=len(value), blob=blob(value), witness=filename)
        if create:
            with path.open('xb') as target:
                target.write(after)
            path.chmod(0o600)
        else:
            fd = os.open(path, os.O_WRONLY | os.O_TRUNC | os.O_CLOEXEC | os.O_NOFOLLOW)
            with os.fdopen(fd, 'wb') as target:
                need(stat.S_ISREG(os.fstat(target.fileno()).st_mode) and os.fstat(target.fileno()).st_nlink == 1,
                     'clone mutation is not an independent regular file')
                target.write(after)
        same(raw(path), after, 'changed physical bytes differ')
        row['mode_after'] = stat.S_IMODE(path.lstat().st_mode)
        changes.append(row)
    def unique(rows, predicate, message):
        selected = [row for row in rows if predicate(row)]
        need(len(selected) == 1, message)
        return selected[0]
    def command_for(label):
        return unique(data['commands'], lambda row: row['label'] == label, 'nonunique actual actor')
    def stream_value(command):
        path = member(corpus, command['raw_streams']['stdout']['path'])
        value = raw(path)
        same(norm(value.decode()), command['stdout'], 'baseline raw/normalized stream differs')
        return path, value
    def update_stream(command, path, after):
        change(path, after)
        command['stdout'] = norm(after.decode('utf-8'))
        command['raw_streams']['stdout'].update(bytes=len(after), blob=blob(after))
    def native(predicate):
        observed = next(row for row in data['observations'] if row['backend'] == 'native' and predicate(row['actual_raw']))
        label = observed['unit'] + '-' + observed['mode'] + '-' + observed['history']
        command = command_for(label)
        path, before = stream_value(command)
        value = decode(before)
        same(value, observed['actual_raw'], 'baseline native stream/ledger differs')
        return observed, command, path, value
    def native_done(observed, command, path, value):
        update_stream(command, path, encoded(value))
        observed['actual_raw'] = deepcopy(value)
        view = deepcopy(value)
        view['words'] = value['words'][:2] if value['ok'] else []
        view['outputs_before'], view['outputs_after'] = value['outputs_before'][:2], value['outputs_after'][:2]
        observed['actual_Result'] = view
    def snapshot(predicate):
        spec = next(row for row in data['planned_actors'] if row['kind'] == 'snapshot' and predicate(row))
        command = command_for(spec['label'])
        path, before = stream_value(command)
        return command, path, decode(before)
    target = dict(control=control['id'], recipe=control['mutation'])
    ident = control['id']
    if ident == 'AC01':
        index = next(i for i, row in enumerate(data['observations']) if row['backend'] == 'native')
        target['removed_identity'] = {key: data['observations'][index][key] for key in ('unit', 'history', 'mode')}
        del data['observations'][index]
    elif ident in ('AC02', 'AC03', 'AC04', 'AC05'):
        predicates = dict(AC02=lambda v: v['ok'] is True and v['words'][:2] == [1, 0],
            AC03=lambda v: v['ok'] is True, AC04=lambda v: v['ok'] is False,
            AC05=lambda v: v['close_attempts'] == 1 and v['read_attempts'] == 0)
        observed, command, path, value = native(predicates[ident])
        target['actor'] = command['label']
        if ident == 'AC02':
            value['words'][1] = value['outputs_after'][1] = 1
        elif ident == 'AC03':
            value['ok'] = 1
        elif ident == 'AC04':
            same(value['outputs_after'], [91, 92, 93], 'not a genuine trap sentinel baseline')
            value['outputs_after'][0] = 77
        else:
            same(sum(event.startswith('close:') for event in value['events']), 1, 'not one consuming close')
            value['events'] = [event for event in value['events'] if not event.startswith('close:')]
            value.update(close_attempts=0, finalizations=0, live=1)
            value['physical'].update(live_before_close=None, live_after_close=None,
                read_and_close_use_exact_opened_file=False)
        native_done(observed, command, path, value)
    elif ident in ('AC06', 'AC07', 'AC13'):
        command, path, value = snapshot(lambda spec: spec['subject'] == 'client' and
            (ident != 'AC06' or spec['unit'].endswith('-inline')))
        target['actor'] = command['label']
        if ident == 'AC06':
            proc = unique(value['interface']['procedures'], lambda p: p['name'] == 'surface_export', 'missing inline entry')
            same(proc['formals'][0]['valueInput'], True, 'inline baseline is not val')
            proc['formals'][0]['valueInput'] = False
        elif ident == 'AC07':
            same(len(value['sources']), 2, 'client/provider closure not exactly two')
            target['removed_provider'] = value['sources'][1][0]
            del value['sources'][1]
        else:
            reader = unique(value['interface']['nominals'], lambda p: p['name'] == 'Reader', 'Reader nominal not unique')
            same(reader['constructible'], False, 'Reader representation was already public')
            reader['constructible'] = True
        update_stream(command, path, encoded(value))
    elif ident == 'AC08':
        sidecar = unique(data['external_receipts'], lambda row: row['path'].endswith('/fresh-Core-build.json'), 'missing build sidecar')
        path = member(corpus, sidecar['path'])
        build = decode(raw(path))
        original = build['tool_artifacts'][0]['blob']
        same(data['fresh_tool_artifacts'][0]['blob'], original, 'baseline ELF ledgers differ')
        altered = ('1' if original[0] == '0' else '0') + original[1:]
        build['tool_artifacts'][0]['blob'] = data['fresh_tool_artifacts'][0]['blob'] = altered
        after = encoded(build)
        change(path, after)
        sidecar.update(bytes=len(after), blob=blob(after))
        target.update(tool=build['tool_artifacts'][0]['path'], before_ELF_blob=original, after_ELF_blob=altered)
    elif ident == 'AC09':
        spec = next(row for row in data['planned_actors'] if row['kind'] == 'export')
        command = command_for(spec['label'])
        prefix, _ = spec['unit'].rsplit('-', 1)
        case, edition = prefix.rsplit('-', 1)
        source = '$RUN_ROOT/Source/' + case + '/' + edition + '.vive'
        need(member(corpus, source).is_file(), 'Source grant replacement missing')
        same(command['argv'], spec['argv'], 'baseline offered/actual export differs')
        for argv in (spec['argv'], command['argv'], command['launcher_argv']):
            need(argv.count('--trust-foreign-module') == 1, 'ambiguous grant argument')
            argv[argv.index('--trust-foreign-module') + 1] = source
        target.update(actor=command['label'], changed_grant=source, launcher_repair=True)
    elif ident == 'AC10':
        spec = next(row for row in data['planned_actors'] if row['kind'] == 'Reference')
        command = command_for(spec['label'])
        path, before = stream_value(command)
        lines = [decode(line) for line in before.decode().splitlines()]
        need(lines and lines[0]['ok'] is True and len(lines[0]['words']) == 2, 'ordinary Reference baseline required')
        observed = unique(data['observations'], lambda row: row['backend'] == 'Reference' and
            row['unit'] == spec['unit'] and row['actual']['inputs'] == lines[0]['inputs'], 'Reference ledger locator ambiguous')
        same(observed['actual'], lines[0], 'baseline Reference stream/observation differs')
        lines[0]['words'][0] = 1 - lines[0]['words'][0]
        lines[0]['words'][1] += 1
        observed['actual'] = deepcopy(lines[0])
        update_stream(command, path, b''.join(encoded(line) for line in lines))
        target.update(actor=command['label'], history=observed['history'], line=0)
    elif ident == 'AC11':
        row = next(row for row in data['files'] if row['path'].startswith('$RUN_ROOT/Source/'))
        path = member(corpus, row['path'])
        before = raw(path)
        need(before.endswith(b'\n'), 'Source baseline lacks terminal LF')
        after = before[:-1] + b' \n'
        change(path, after)
        row['text'] = norm(after.decode())
        target['source'] = row['path']
    elif ident == 'AC12':
        path = member(corpus, data['cleanup'][0]['path'])
        need(path.parent.is_dir(), 'retired binary parent missing')
        change(path, b'harmless offline corruption marker; never execute\n', create=True)
        need(not path.lstat().st_mode & 0o111, 'corruption marker is executable')
        target['retired_path'] = data['cleanup'][0]['path']
    else:
        raise ValueError('unimplemented frozen corruption control')
    if ident != 'AC12':
        change(corpus / 'report.json', encoded(data))
    need(changes, 'mutation has no changed bytes')
    return dict(**target, changes=changes, semantic_mutations=1,
                note='JSON reserialization and duplicated stream/ledger/hash repairs are mechanical')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True)
    for name in ('artifacts', 'origin-root', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    need(Path(__file__).resolve() == ROOT / PUBLIC, 'promote/commit reviewed controls first')
    need(re.fullmatch('[0-9a-f]{40}', args.source_revision), 'full producing source pin required')
    source, origin, out = args.artifacts.absolute(), args.origin_root.absolute(), args.output.absolute()
    need(source.resolve(strict=True) == source and out.resolve() == out, 'canonical input/output required')
    need(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local' and not out.exists(), 'fresh owned ignored output required')
    need(not out.is_relative_to(source) and not source.is_relative_to(out), 'input/output overlap')
    need(origin.is_absolute() and '..' not in origin.parts, 'canonical original checkout basis required')
    out.mkdir(mode=0o700)
    report = dict(status='running', source_revision=args.source_revision, auditor_revision=AUDIT,
        producer=PRODUCER, input=str(source), origin_root=str(origin), argv=sys.argv, cases=[],
        reader_modes=['normal', 'optimized'], first_failure=None, remaining_clones=[],
        limits='13 targeted faults, not exhaustive corruption resistance or cryptographic provenance; '
        'one completed normal-producer corpus, two serial reader modes. No client/compiler/provider/native replay.')
    current, active = 'setup', 0
    protected = {}
    def write(path, value):
        path.write_bytes(encoded(value))
    def save():
        write(out / 'report.json', report)
    def git(*words):
        need(words[0] in ('show', 'rev-parse', 'status', 'check-ignore'), 'non-read-only control Git action')
        done = subprocess.run(['git', *words], cwd=ROOT, capture_output=True, timeout=60)
        need(done.returncode == 0 and not done.stderr, 'Git source read failed')
        return done.stdout
    def guard():
        same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD moved')
        same(git('status', '--porcelain', '--untracked-files=normal'), b'', 'dirty producing checkout')
        for path, expected in protected.items():
            same(raw(path), expected, 'controls/auditor/helper input changed')
    save()
    try:
        guard()
        same(git('check-ignore', str(out.relative_to(ROOT))).strip(), str(out.relative_to(ROOT)).encode(), 'output is not ignored')
        own = git('show', args.source_revision + ':' + PUBLIC)
        same(raw(Path(__file__).resolve()), own, 'executed controls differ from Git source')
        protected[Path(__file__).resolve()] = own
        (out / 'controls.py').write_bytes(own)
        protected[out / 'controls.py'] = own
        plan_raw = git('show', AUDIT + ':' + HERE + 'audit-controls-plan.json')
        same(blob(plan_raw), PLAN_BLOB, 'wrong preregistered13 plan object')
        (out / 'plan.json').write_bytes(plan_raw)
        protected[out / 'plan.json'] = plan_raw
        plan = decode(plan_raw)
        same([row['id'] for row in plan['controls']], ['AC%02d' % n for n in range(1, 14)], 'wrong13 frozen controls')
        same(plan['producer'], PRODUCER, 'wrong planned producer')
        tools = out / 'auditor'
        tools.mkdir()
        audit_raw = git('show', AUDIT + ':' + HERE + 'audit.py')
        same(blob(audit_raw), AUDIT_BLOB, 'wrong corrected final auditor object')
        audit_path = tools / 'audit.py'
        audit_path.write_bytes(audit_raw)
        protected[audit_path] = audit_raw
        process_raw = git('show', PROCESS + ':surface/tests/cross_layer/processes.py')
        same(blob(process_raw), PROCESS_BLOB, 'wrong qualified binary process helper')
        process_path = tools / 'processes.py'
        process_path.write_bytes(process_raw)
        protected[process_path] = process_raw
        helper = types.ModuleType('_edited_corrupt_process')
        exec(compile(process_raw, 'git:' + PROCESS + ':processes.py', 'exec'), helper.__dict__)
        report['sources'] = dict(auditor=dict(git=AUDIT, blob=AUDIT_BLOB), plan=dict(git=AUDIT, blob=PLAN_BLOB),
                                 processes=dict(git=PROCESS, blob=PROCESS_BLOB))
        header = decode(raw(source / 'report.json'))
        same([header['source_revision'], header['status'], header['python_optimize']],
             [PRODUCER, 'passed-focused-edited19-Source-Core-Reference-native', 0], 'completed normal producer required')
        expected_files = len(header['files'])
        del header
        original = inventory(source)
        write(out / 'input-inventory.json', original)
        report['input_inventory'] = dict(files=len(original), bytes=sum(row['bytes'] for row in original),
                                        blob=blob(encoded(original)))
        expected_success = dict(status=PASSED, producing_revision=PRODUCER, mode='normal', actors=1064,
            snapshots=153, paired_histories=19, Reference=114, native=342, exports=36, grant_refusals=108,
            builds=108, retired=108, retained_files=expected_files,
            limits='Saved finite informed/reused receipts only; no replay, source/executable seal, static parity, '
                   'editor/facts authority, native theorem or whole-agent/cost claim.')
        def invoke(case, label, corpus, optimized):
            nonlocal active
            guard()
            need(active == 0, 'readers must remain serial')
            directory = case / label
            directory.mkdir()
            argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if optimized else []), str(audit_path),
                '--artifacts', str(corpus), '--origin-root', str(origin), '--mode', 'normal']
            actor = dict(label=label, argv=argv, cwd=str(ROOT), environment=ENV, outcome='attempted')
            write(directory / 'process.json', actor)
            active = 1
            try:
                result = helper.run_process(argv, cwd=ROOT, env=ENV, timeout=300, binary=True)
            except BaseException as error:
                for name in ('stdout', 'stderr'):
                    (directory / (name + '.bin')).write_bytes(getattr(error, name, b'') or b'')
                actor['outcome'] = type(error).__name__
                write(directory / 'process.json', actor)
                raise
            finally:
                active = 0
            for name in ('stdout', 'stderr'):
                (directory / (name + '.bin')).write_bytes(getattr(result, name))
            actor.update(outcome='completed', returncode=result.returncode,
                         stdout_bytes=len(result.stdout), stderr_bytes=len(result.stderr))
            write(directory / 'process.json', actor)
            guard()
            return result
        for optimized in (False, True):
            reader_mode = 'optimized' if optimized else 'normal'
            for control in plan['controls']:
                current = reader_mode + '-' + control['id']
                guard()
                same(inventory(source), original, 'original corpus changed')
                case = out / current
                case.mkdir()
                corpus = case / 'corpus'
                corpus.mkdir(mode=0o700)
                row = dict(id=control['id'], reader_mode=reader_mode, recipe=control,
                           status='copying', clone_retired=False)
                report['cases'].append(row)
                report['remaining_clones'].append(str(corpus))
                save()
                for item in original:
                    target = corpus / item['path']
                    target.parent.mkdir(parents=True, exist_ok=True)
                    handle, before = stream(source / item['path'])
                    with handle, target.open('xb') as destination:
                        shutil.copyfileobj(handle, destination, length=1024 * 1024)
                        same(info(os.fstat(handle.fileno())), info(before), 'source changed while copying')
                    target.chmod(item['mode'])
                same(inventory(corpus), original, 'fresh independent copy differs')
                baseline = invoke(case, 'unchanged', corpus, optimized)
                same([baseline.returncode, baseline.stderr], [0, b''], 'unchanged-copy reader failed')
                same(decode(baseline.stdout), expected_success, 'wrong unchanged-copy audit scope/result')
                same(inventory(corpus), original, 'positive reader modified corpus')
                row.update(status='mutating', unchanged='passed')
                save()
                evidence = case / 'changed-bytes'
                evidence.mkdir()
                mutation = mutate(corpus, control, evidence, origin)
                write(case / 'mutation.json', mutation)
                row['mutation'] = mutation
                changed = inventory(corpus)
                old_map, new_map = ({r['path']: r for r in entries} for entries in (original, changed))
                changed_paths = {path for path in old_map.keys() | new_map.keys() if old_map.get(path) != new_map.get(path)}
                same(changed_paths, {r['path'] for r in mutation['changes']}, 'undeclared clone changes')
                row.update(status='reading-corruption', mutated_inventory_blob=blob(encoded(changed)))
                save()
                gc.collect()
                rejected = invoke(case, 'corrupt', corpus, optimized)
                same([rejected.returncode, rejected.stdout], [1, b''], 'corruption accepted or reader failed outside expected refusal')
                tail = rejected.stderr.decode('utf-8', errors='strict').splitlines()
                need(tail and tail[-1].startswith('ValueError: '), 'unexpected reader crash is not a qualified rejection')
                same(tail[-1], 'ValueError: ' + CAUSES[control['id']], 'wrong independent corruption refusal predicate')
                same(inventory(corpus), changed, 'negative reader modified corpus')
                row.update(status='rejected', reader_failure=tail[-1])
                need(active == 0 and corpus == case / 'corpus' and corpus.resolve(strict=True) == corpus and
                     corpus.is_relative_to(out) and corpus.lstat().st_uid == os.getuid(), 'unsafe owned clone retirement')
                # Successful inventory above rejects symlinks/special files. No hardlink
                # copies were created; delete only this completed task-owned corpus.
                same(inventory(corpus), changed, 'clone changed before retirement')
                shutil.rmtree(corpus)
                row['clone_retired'] = True
                report['remaining_clones'].remove(str(corpus))
                save()
        same([(r['reader_mode'], r['id']) for r in report['cases']],
             [(mode, 'AC%02d' % n) for mode in ('normal', 'optimized') for n in range(1, 14)], 'incomplete/reordered26 controls')
        need(all(r['unchanged'] == 'passed' and r['status'] == 'rejected' and r['clone_retired'] is True
             for r in report['cases']), 'incomplete control qualification')
        same(inventory(source), original, 'original corpus changed after controls')
        guard()
        report.update(status='passed-focused-edited-offline-corruption-controls',
            independent_controls=13, mutations=26, unchanged_copy_positives=26, reader_processes=52,
            retired_clones=26, current_ELFs_touched=False, target_replay=False)
    except BaseException as error:
        report.update(status='failed', first_failure=dict(stage=current, type=type(error).__name__, message=str(error)))
        raise
    finally:
        save()
    print(json.dumps({key: report[key] for key in ('status', 'independent_controls', 'mutations',
        'unchanged_copy_positives', 'reader_processes', 'retired_clones')}, sort_keys=True))


if __name__ == '__main__':
    main()
