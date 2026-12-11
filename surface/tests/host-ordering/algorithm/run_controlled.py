#!/usr/bin/env python3
"""Qualify the separately frozen eight guard and six ordinary-error histories.

Each intentionally false projection fixture preserves the six original headers,
five other bodies and one rebased import. No huge container or policy loop is
needed for the upper Count bound; that subject is the direct Count wrapper.

Live checkpoints use report.journal.jsonl and a small progress.json. The final
report.json appears after cleanup and validation. `recover JOURNAL` only
inspects retained state; it never resumes actors or grants qualification.
"""
import argparse
from copy import deepcopy
from importlib import import_module
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

e = import_module('surface.tests.host-ordering.algorithm.controlled_evidence')
require, same, decode = e.require, e.same, e.decode


def _journal_require(ok, message):
    if not ok:
        raise ValueError(message)


def _journal_dump(value):
    return json.dumps(value, ensure_ascii=True, allow_nan=False, separators=(',', ':'))


def _journal_decode(text):
    def pairs(items):
        result = {}
        for key, value in items:
            _journal_require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def invalid_constant(value):
        raise ValueError('nonfinite JSON number: ' + value)
    def finite_float(value):
        parsed = float(value)
        _journal_require(math.isfinite(parsed), 'nonfinite JSON number: ' + value)
        return parsed
    return json.loads(text, object_pairs_hook=pairs, parse_constant=invalid_constant,
                      parse_float=finite_float)


def _journal_sync_directory(path):
    descriptor = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try: os.fsync(descriptor)
    finally: os.close(descriptor)


def recover_journal(path):
    """Return committed checkpoint state, sealed flag and torn-tail flag.

    An unsealed state is incomplete even when its proposed report.status says
    passed. Never skip a bad complete line or automatically resume execution.
    """
    state, collections, expected, sealed, torn = None, (), 0, False, False
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(descriptor, 'rb') as stream:
        _journal_require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), 'journal is not a regular file')
        for line in stream:
            if not line.endswith(b'\n'):
                torn = True
                break
            _journal_require(not sealed, 'records after seal')
            event = _journal_decode(line.decode('utf-8'))
            _journal_require(type(event) is dict and type(event.get('seq')) is int and event['seq'] == expected, 'sequence gap/duplicate/reorder')
            expected += 1
            if state is None:
                _journal_require(set(event) == {'version', 'seq', 'collections', 'report'} and type(event['version']) is int and event['version'] == 1, 'bad journal header')
                state, collections = event['report'], event['collections']
                _journal_require(type(state) is dict and type(collections) is list and all(type(key) is str for key in collections), 'bad initial report')
                _journal_require(len(collections) == len(set(collections)) and all(type(state.get(key)) is list for key in collections), 'bad collections')
                continue
            if set(event) == {'seq', 'seal'}:
                _journal_require(event['seal'] is True, 'bad seal'); sealed = True; continue
            _journal_require(set(event) == {'seq', 'ops'} and type(event['ops']) is list and event['ops'], 'bad checkpoint')
            for op in event['ops']:
                _journal_require(type(op) is dict, 'bad operation object')
                if op.get('op') == 'meta':
                    _journal_require(set(op) == {'op', 'value'} and type(op['value']) is dict and not set(op['value']) & set(collections), 'bad metadata')
                    for key in list(state):
                        if key not in collections and key not in op['value']: del state[key]
                    state.update(op['value'])
                else:
                    _journal_require(set(op) == {'op', 'collection', 'index', 'value'} and op['collection'] in collections and type(op['index']) is int, 'bad row operation')
                    target, index = state[op['collection']], op['index']
                    if op['op'] == 'append':
                        _journal_require(index == len(target), 'append gap/overwrite'); target.append(op['value'])
                    else:
                        _journal_require(op['op'] == 'row' and 0 <= index < len(target), 'bad row replacement'); target[index] = op['value']
    _journal_require(state is not None, 'missing complete header')
    return state, sealed and not torn, torn


class CheckpointJournal:
    def __init__(self, directory, report, normalize=lambda value: value):
        self.directory = Path(directory)
        self.path = self.directory / 'report.journal.jsonl'
        self.normalize = normalize; self.seq = 0; self.poisoned = False; self.sealed = False
        self.progress_identity, self.progress_at = None, 0.0
        self.collections = tuple(key for key in ('commands', 'git_commands', 'artifacts', 'fixtures', 'cleanup') if key in report)
        normalized = normalize(report)
        self.lengths = {key: len(normalized[key]) for key in self.collections}
        self.tails = {key: (len(normalized[key])-1, _journal_dump(normalized[key][-1])) for key in self.collections if normalized[key]}
        self.meta = _journal_dump({key: value for key, value in normalized.items() if key not in self.collections})
        self.encodings = {}
        descriptor = os.open(self.path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_APPEND | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
        self.stream = os.fdopen(descriptor, 'wb')
        try:
            self._write(dict(version=1, seq=0, collections=list(self.collections), report=normalized))
            _journal_sync_directory(self.directory)
        except BaseException:
            self.stream.close()
            raise

    def _write(self, event):
        _journal_require(not self.poisoned and not self.sealed, 'journal is closed or poisoned')
        try:
            encoded = (_journal_dump(event) + '\n').encode('utf-8')
            _journal_require(self.stream.write(encoded) == len(encoded), 'short journal write')
            self.stream.flush(); os.fsync(self.stream.fileno())
        except BaseException:
            self.poisoned = True
            raise
        self.seq += 1

    def _encode(self, key, value):
        # The metadata and each collection tail can change in place.
        raw = _journal_dump(value)
        cached = self.encodings.get(key)
        if cached is not None and cached[0] == raw:
            return cached[1]
        encoded = _journal_dump(self.normalize(value))
        self.encodings[key] = raw, encoded
        return encoded

    def checkpoint(self, report):
        _journal_require(not self.sealed and not self.poisoned, 'journal sealed or poisoned')
        ops = []
        meta = {key: value for key, value in report.items() if key not in self.collections}
        encoded = self._encode('meta', meta)
        if encoded != self.meta:
            ops.append(dict(op='meta', value=_journal_decode(encoded)))
            self.meta = encoded
        for key in self.collections:
            rows = report[key]; old = self.lengths[key]
            _journal_require(type(rows) is list and len(rows) >= old, 'collection shrank')
            if old:
                encoded = self._encode(key, rows[old-1])
                if self.tails[key] != (old-1, encoded):
                    ops.append(dict(op='row', collection=key, index=old-1, value=_journal_decode(encoded)))
                    self.tails[key] = (old-1, encoded)
            for index in range(old, len(rows)):
                encoded = self._encode(key, rows[index])
                ops.append(dict(op='append', collection=key, index=index, value=_journal_decode(encoded)))
                self.tails[key] = (index, encoded)
            self.lengths[key] = len(rows)
        if ops: self._write(dict(seq=self.seq, ops=ops))

    def finalize(self, report, validate):
        """Existing receipt validator is mandatory; no status marker substitutes."""
        self.checkpoint(report)
        state, sealed, torn = recover_journal(self.path)
        _journal_require(not sealed and not torn, 'cannot finalize damaged journal')
        _journal_require(_journal_dump(state) == _journal_dump(self.normalize(report)), 'unjournaled earlier mutation or order change')
        validate(state)
        self._write(dict(seq=self.seq, seal=True)); self.sealed = True
        materialize_journal(self.path, self.directory / 'report.json', validate)

    def close(self): self.stream.close()

    def progress(self, report, *, force=False):
        """Small live view; never an input to qualification validation."""
        now = time.monotonic()
        if not force and now - self.progress_at < 0.25: return
        path = self.directory / 'progress.json'
        if self.progress_identity is None:
            _journal_require(not path.exists() and not path.is_symlink(), 'progress path already exists')
        else:
            before = path.lstat()
            _journal_require(stat.S_ISREG(before.st_mode) and (before.st_dev, before.st_ino) == self.progress_identity, 'progress file was replaced')
        rows = report.get('commands', [])
        value = dict(progress_only=True, status=report.get('status'), last_actor=rows[-1].get('label') if rows else None,
                     counts={key: len(report[key]) for key in self.collections}, sequence=self.seq - 1,
                     final_report_exists=(self.directory / 'report.json').is_file())
        temporary = path.with_name('progress.tmp')
        with temporary.open('x', encoding='utf-8') as stream:
            stream.write(json.dumps(value) + '\n'); stream.flush(); os.fsync(stream.fileno())
        temporary.replace(path); _journal_sync_directory(self.directory)
        current = path.lstat(); self.progress_identity = (current.st_dev, current.st_ino); self.progress_at = now


def materialize_journal(journal, destination, validate):
    state, sealed, torn = recover_journal(journal)
    _journal_require(sealed and not torn, 'incomplete journal cannot publish a report')
    write_report_exclusive(destination, state, validate)


def write_report_exclusive(destination, report, validate):
    """Publish one complete report, preserving existing files and symlinks."""
    validate(report)
    destination = Path(destination); temporary = destination.with_name(destination.name + '.tmp')
    installed, identity = False, None
    try:
        with temporary.open('x', encoding='utf-8') as stream:
            opened = os.fstat(stream.fileno()); identity = (opened.st_dev, opened.st_ino)
            stream.write(json.dumps(report, indent=2) + '\n'); stream.flush(); os.fsync(stream.fileno())
        os.link(temporary, destination); installed = True
        _journal_sync_directory(destination.parent)
    except BaseException:
        if installed:
            current = destination.lstat()
            if stat.S_ISREG(current.st_mode) and (current.st_dev, current.st_ino) == identity: destination.unlink()
        raise
    finally:
        if identity is not None:
            current = temporary.lstat()
            if stat.S_ISREG(current.st_mode) and (current.st_dev, current.st_ino) == identity: temporary.unlink()


def validate_failed_report(report):
    _journal_require(report.get('status') == 'failed' and type(report.get('error')) is str and report['error'], 'not an explicit failed report')


def recover_main(argv=None):
    """Inspect a journal without running actors or granting qualification."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('journal', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args(argv)
    try:
        report, sealed, torn = recover_journal(args.journal)
        summary = dict(journal_state='sealed' if sealed else 'incomplete', torn_tail=torn,
                       recorded_status=report.get('status'), qualification='not-revalidated')
        if args.output:
            recovered = _journal_decode(_journal_dump(report))
            recovered['status'] = 'recovered-unvalidated' if sealed else 'incomplete'
            recovered['journal_recovery'] = summary
            write_report_exclusive(args.output, recovered, lambda value: _journal_require(value['status'] in ('incomplete', 'recovered-unvalidated'), 'recovery cannot manufacture success'))
        print(json.dumps(summary)); return 0
    except Exception as error:
        print('RECOVERY FAILED:', error, file=sys.stderr); return 1


def read_regular(path):
    """Read an owned artifact while refusing equal-content symlink substitution."""
    path = Path(path); before = path.lstat()
    require(stat.S_ISREG(before.st_mode), 'artifact is not a regular file: ' + str(path))
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(descriptor, 'r', encoding='utf-8') as stream:
        opened = os.fstat(stream.fileno())
        require(stat.S_ISREG(opened.st_mode) and (opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino), 'artifact changed while opening')
        text = stream.read()
    after = path.lstat()
    require(stat.S_ISREG(after.st_mode) and (after.st_dev, after.st_ino) == (opened.st_dev, opened.st_ino), 'artifact was replaced during reading')
    return text


def implementation_state(out, fixtures):
    paths = {name: ROOT / name for name in (e.SOURCE, e.WRAPPERS, e.PROVIDER, e.HOST)}
    paths.update({fixture['path']: out / fixture['id'] / 'provider.vive' for fixture in fixtures})
    return {name: dict(kind='regular-file', canonical=str(path.resolve()),
                      mode=format(stat.S_IMODE(path.lstat().st_mode), '04o'), text=read_regular(path))
            for name, path in paths.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use an isolated ignored run directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", status='running', commands=[], git_commands=[], artifacts=[], fixtures=[], cleanup=[], recovered_allocated_bytes=0,
                  artifacts_verified=False, artifacts_relative=out.relative_to(ROOT).as_posix(), coverage={k: 0 for k in e.COUNTS},
                  source_execution=False, reference_execution=False, native_execution=False,
                  separate_cohorts=deepcopy(e.SEPARATE),
                  environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), RUSTUP_AUTO_INSTALL='0'),
                  limits='Eight frozen constant-provider histories and six ordinary-error substitutions. False projection '
                         'providers are diagnostic fixtures, not production adapters. The upper Count bound uses the direct '
                         'getter wrapper; no huge host allocation or loop. Source guards/errors/short-circuit values are observed, '
                         'not getter-call traces. Reused host/allocator observers are trusted. No purity/coherence/lifetime theorem, '
                         'universal no-copy, token-efficiency, cost or performance result; role/misuse controls remain separate.')
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}
    owned, artifacts = [], {}

    def norm(text): return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value): return decode(norm(json.dumps(value)))
    def save():
        journal.checkpoint(report)
        journal.progress(report)
    def protection():
        return normalized(implementation_state(out, report['fixtures']))
    def git(*argv):
        row = dict(label='git-' + str(len(report['git_commands'])), argv=list(map(norm, ['git', *argv])), cwd='$VIVE_ROOT')
        try: p = run_process(['git', *argv], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['git_commands'].append(row); save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); report['git_commands'].append(row); save()
        require(p.returncode == 0 and not p.stderr, 'controlled source guard failed: ' + p.stderr)
        return p.stdout
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during controlled campaign')
        same(git('status', '--porcelain', '--', *e.DEPENDENCIES, *e.INITIALIZERS), '', 'guarded controlled dependency is dirty')
        require(not any((ROOT / path).exists() or (ROOT / path).is_symlink() for path in e.INITIALIZERS), 'unreviewed package initializer appeared')
    def actor(spec):
        unchanged()
        argv = [arg.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for arg in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT))
        item = spec.get('unit'); artifact = None
        if item:
            directory = out / item['id']
            if spec['kind'] == 'emit': directory.mkdir(); artifact = dict(id=item['id']); artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if spec['kind'] == 'reference':
                artifact['inputs'] = e.reference_inputs(item); (directory / 'inputs.json').write_text(json.dumps(artifact['inputs']) + '\n')
                report['source_execution'] = report['reference_execution'] = True
            if spec['kind'] == 'build': owned.append(Path(argv[-1]))
            if spec['kind'] == 'native': report['native_execution'] = True
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], protected_before=protection())
        same(row['protected_before'], report['protection'], 'implementation changed before actor')
        try: p = run_process(argv, cwd=cwd, timeout=180, env=env)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or ''))
            report['commands'].append(row); save()
            try: row['protected_after'] = protection()
            except BaseException as capture_error: row['protected_after_error'] = str(capture_error)
            save(); raise
        row.update(returncode=p.returncode, stdout=norm(p.stdout), stderr=norm(p.stderr)); report['commands'].append(row); save()
        row['protected_after'] = protection(); save(); same(row['protected_after'], report['protection'], 'actor changed implementation bytes/modes')
        require(p.returncode == 0 and not p.stderr, spec['label'] + ': ' + str(p.returncode) + ' ' + p.stderr[-2000:])
        text = row['stdout']; kind = spec['kind']
        if kind == 'provider': e.check_snapshot(decode(text), old_plan, fixtures[spec['history']['id']])
        elif kind == 'api': same(decode(text), e.expected_api(spec['history'], plan, old_plan), 'wrong controlled API')
        elif kind == 'check':
            same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=12 if spec['history']['cohort'] == 'count_wrapper' else 7, core_admission='not-run'), 'wrong checked wrapper shape')
        elif kind == 'admit': require(text.startswith('checked '), 'actual Core admission missing')
        elif kind == 'emit':
            artifact.update(core=norm((directory / 'generated.vive').read_text()), map=normalized(decode((directory / 'source-map.json').read_text())))
            e.base.audit_bodies(e.frozen(e.source_path(spec['history'])), fixtures[spec['history']['id']]['text'], artifact['core'])
        elif kind == 'snapshot': artifact['snapshot'] = decode(text); e.check_snapshot(artifact['snapshot'], old_plan, fixtures[spec['history']['id']], item, artifact)
        elif kind == 'reference': artifact['reference'] = decode(text); same(artifact['reference'], e.reference_expected(item, plan), 'wrong frozen controlled Reference literals')
        elif kind == 'export':
            artifact['rust'] = text; (directory / 'generated.rs').write_text(p.stdout)
            artifact['observer'] = e.render_observer(item); (directory / 'observer.rs').write_text(artifact['observer'])
        elif kind == 'native': same(decode(text), e.native_expected(spec['history'], plan), 'wrong frozen controlled native literals')
        unchanged(); save(); return text
    def cleanup():
        recorded = {row['path'] for row in report['cleanup']}
        for path in owned:
            if norm(path) in recorded: continue
            consumers = []
            for process in Path('/proc').iterdir():
                if process.name.isdigit():
                    try:
                        if (process / 'exe').resolve() == path: consumers.append(int(process.name))
                    except (OSError, RuntimeError): pass
            row = dict(path=norm(path), active_consumers=consumers, removed=False, recovered_allocated_bytes=0)
            if not consumers and path.is_file() and not path.is_symlink():
                require(path.parent.resolve().is_relative_to(out), 'cleanup escaped owned run')
                row['recovered_allocated_bytes'] = path.stat().st_blocks * 512; path.unlink(); row['removed'] = True
            elif not consumers and not path.exists(): row['removed'] = True
            report['cleanup'].append(row)
        report['recovered_allocated_bytes'] = sum(row['recovered_allocated_bytes'] for row in report['cleanup']); save()
    journal = CheckpointJournal(out, report, normalized)
    result, interrupted = 1, None
    try:
        save()
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE for the bounded qualification')
        report['initializers_before'] = [dict(path=path, present=(ROOT / path).exists() or (ROOT / path).is_symlink()) for path in e.INITIALIZERS]
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'tool revision resolved elsewhere')
        unchanged(); same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'Core differs from actual build')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'controlled artifacts are not ignored')
        report['source_objects'] = {path: git('rev-parse', report['source_revision'] + ':' + path).strip() for path in e.DEPENDENCIES}
        for path, revision in e.FREEZES.items(): same(git('show', revision + ':' + path), (ROOT / path).read_text(), 'changed frozen controlled input')
        report['freezes'] = [dict(path=path, revision=revision) for path, revision in e.FREEZES.items()]
        plan, old_plan, behavior = e.contracts(); report['contracts'] = dict(plan=plan, source_plan=old_plan, behavior=behavior)
        fixtures = {}
        for row in e.histories(plan).values():
            fixture = e.provider_fixture(row, report['artifacts_relative']); directory = out / row['id']; directory.mkdir()
            (directory / 'provider.vive').write_text(fixture['text'])
            fixtures[row['id']] = fixture; report['fixtures'].append(fixture)
            e.base.audit_bodies(e.frozen(e.source_path(row)), fixture['text'])
        report['protection'] = protection(); save()
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake, args.rustc)]; require(all(paths), 'controlled tool is unavailable')
        python, lake, rustc = [Path(path).absolute() for path in paths]
        report['tools'] = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target='pending')
        preliminary = e.obligations(report, plan, old_plan, behavior)
        actor(preliminary[0]); verbose = actor(preliminary[1])
        hosts = [line.removeprefix('host: ') for line in verbose.splitlines() if line.startswith('host: ')]
        require(len(hosts) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', hosts[0]) is not None, 'missing unique actual Rust host target')
        report['tools']['target'] = hosts[0]
        for spec in e.obligations(report, plan, old_plan, behavior)[2:]: actor(spec)
        for artifact in report['artifacts']:
            directory = out / artifact['id']
            for name, key in (('generated.vive', 'core'), ('generated.rs', 'rust'), ('observer.rs', 'observer')):
                same(norm(read_regular(directory / name)), artifact[key], 'final controlled source artifact changed')
            same(normalized(decode(read_regular(directory / 'source-map.json'))), artifact['map'], 'final Source map changed')
            same(decode(read_regular(directory / 'inputs.json')), artifact['inputs'], 'final Reference input tape changed')
        same(protection(), report['protection'], 'final protected fixture/source changed')
        report['artifacts_verified'] = True; unchanged(); cleanup()
        report['initializers_after'] = [dict(path=path, present=(ROOT / path).exists() or (ROOT / path).is_symlink()) for path in e.INITIALIZERS]
        report['coverage'] = deepcopy(e.COUNTS); report['status'] = e.PASSED
        report['validated'] = e.validate_report(normalized(report), plan, old_plan, behavior); save()
        result = 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error))
        try: save()
        except BaseException as journal_error: report['journal_error'] = type(journal_error).__name__ + ': ' + str(journal_error)
        if isinstance(error, (KeyboardInterrupt, SystemExit)): interrupted = error
    finally:
        try: cleanup()
        except BaseException as error:
            result = 1
            report.update(status='failed', error='cleanup: ' + type(error).__name__ + ': ' + str(error))
        try:
            validator = (lambda data: e.validate_report(data, plan, old_plan, behavior)) if result == 0 else validate_failed_report
            journal.finalize(report, validator)
        except BaseException as error:
            result = 1
            report.update(status='failed', journal_error=type(error).__name__ + ': ' + str(error))
            report.setdefault('error', 'journal finalization failed')
            try: write_report_exclusive(out / 'report.json', normalized(report), validate_failed_report)
            except BaseException as publication_error: report['publication_error'] = str(publication_error)
        try: journal.progress(report, force=True)
        except BaseException: pass
        journal.close()
    if interrupted is not None: raise interrupted
    if result == 0:
        print('PASS: controlled8 + ordinary-errors6; 28 Reference/56 native/56 Rust builds; role/misuse cohorts are separate')
    else: print('FAIL:', report.get('error', report.get('journal_error', 'qualification failed')), file=sys.stderr)
    return result


if __name__ == '__main__':
    raise SystemExit(recover_main(sys.argv[2:]) if sys.argv[1:2] == ['recover'] else main())
