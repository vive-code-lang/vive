"""Pure checks of the actual receiver frozen() method; no receiver factory/targets."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from types import SimpleNamespace

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'surface/AGENTS.md').is_file())
RECORDER = ROOT / 'surface/tests/resources/count-iteration/runtime.py'
RECORDER_BLOB = '9bbbe0ad968c04bb5d605d8ee414358186b7bc2c'
REVISION = '1' * 40  # Virtual Git fixture only: not an actual commit or approval.
MEMBER = 'providers/reader.vive'
TEXT = 'independent retained input\n'


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def same(actual, expected, message):
    need(json.dumps(actual, sort_keys=True, allow_nan=False) ==
         json.dumps(expected, sort_keys=True, allow_nan=False), message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receiver', dest='draft', type=Path, default=ROOT / 'surface/tests/pattern-in-scope/replay.py')
    parser.add_argument('--receiver-blob', dest='draft_blob', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.absolute()
    need(out.resolve() == out and (out.is_relative_to(ROOT / '.local') or out.is_relative_to(Path('/tmp'))) and not os.path.lexists(out), 'fresh local or temporary task output required')
    out.mkdir(mode=0o700)
    report = dict(schema='pattern-in-scope-pure-reuse-controls/1', status='running',
        optimization=sys.flags.optimize, interpreter=sys.executable, cases=[], first_failure=None,
        process_attempts=0, factory_attempts=0, targets=0,
        limits='Virtual Git text and real owned files only. Selected actual Python definitions are directly compiled; '
               'no module/factory/compiler/provider/Core/runtime import or execution, no actual Git query, '
               'no installation/approval/runtime/native result or adversarial filesystem theorem.')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2, allow_nan=False) + '\n')

    def forbidden(*unused, **ignored):
        report['process_attempts'] += 1
        raise RuntimeError('pure reuse control attempted Popen')

    def factory_forbidden(*unused, **ignored):
        report['factory_attempts'] += 1
        raise RuntimeError('pure reuse control attempted receiver factory')

    original_popen = subprocess.Popen
    subprocess.Popen = forbidden
    try:
        need(not any(n.startswith('surface.compiler') for n in sys.modules), 'compiler was already imported')
        draft_raw, recorder_raw = args.draft.read_bytes(), RECORDER.read_bytes()
        same(blob(draft_raw), args.draft_blob, 'draft does not match the externally selected source blob')
        same(blob(recorder_raw), RECORDER_BLOB, 'published recorder source differs')
        report['sources'] = [dict(path=str(args.draft), bytes=len(draft_raw), blob=blob(draft_raw)),
                             dict(path=str(RECORDER), bytes=len(recorder_raw), blob=blob(recorder_raw))]
        (out / 'draft-source.py').write_bytes(draft_raw)
        (out / 'recorder-source.py').write_bytes(recorder_raw)
        parsed = ast.parse(draft_raw, filename=str(args.draft))
        driver_def = next(node for node in parsed.body if isinstance(node, ast.FunctionDef) and node.name == 'driver_class')
        namespace = dict(need=need, factory=factory_forbidden)
        exec(compile(ast.Module(body=[driver_def], type_ignores=[]), str(args.draft), 'exec',
                     dont_inherit=True, optimize=sys.flags.optimize), namespace)
        recorder_class = next(node for node in ast.parse(recorder_raw).body
                              if isinstance(node, ast.ClassDef) and node.name == 'Receiver')
        methods = [next(node for node in recorder_class.body
                        if isinstance(node, ast.FunctionDef) and node.name == name)
                   for name in ('regular', 'retain')]
        recorder_namespace = dict(require=need, stat=stat)
        exec(compile(ast.Module(body=methods, type_ignores=[]), str(RECORDER), 'exec',
                     dont_inherit=True, optimize=sys.flags.optimize), recorder_namespace)

        class Recorder:
            regular = recorder_namespace['regular']
            retain = recorder_namespace['retain']

            def __init__(self, path):
                self.out = path
                self.out.mkdir(mode=0o700)
                self.protected, self.data = {}, dict(files=[])
                self.offered, self.git_calls, self.keep_calls = TEXT, [], 0

            def git(self, *argv):
                same(list(argv), ['show', REVISION + ':' + MEMBER], 'unexpected virtual Git call')
                self.git_calls.append(list(argv))
                return self.offered

            def norm(self, value):
                return str(value).replace(str(self.out), '$CASE')

            def save(self):
                pass

        class MinimalBase:
            def __init__(self, *unused, **ignored):
                factory_forbidden()

            def keep(self, path, text, role):
                self.r.keep_calls += 1
                self.r.retain(path, text, role=role)
                return path

        replay_class = namespace['driver_class'](SimpleNamespace(Replay=MinimalBase, same=same))
        report['selected_definitions'] = dict(driver_class=[driver_def.lineno, driver_def.end_lineno],
            recorder={node.name: [node.lineno, node.end_lineno] for node in methods},
            call='actual driver_class.Replay.frozen; __init__/factory/preflight never called')

        def actor(name):
            recorder = Recorder(out / name)
            instance = object.__new__(replay_class)
            instance.r = recorder
            return instance, recorder, recorder.out / 'inputs' / REVISION / MEMBER

        def positive(name):
            instance, recorder, target = actor(name)
            values = [instance.frozen(REVISION, MEMBER) for _ in range(3)]
            same(values, [TEXT, TEXT, TEXT], 'repeated protected input returned different text')
            same([len(recorder.git_calls), recorder.keep_calls, len(recorder.data['files']), len(recorder.protected)],
                 [3, 1, 1, 1], 'shared input did not refresh Git while retaining exactly once')
            same(recorder.regular(target), TEXT, 'positive retained bytes/mode changed')
            report['cases'].append(dict(id=name, kind='positive', reads=3, retentions=1, result=values))
            save()

        positive('initial-positive')
        faults = (
            ('changed-offered', ValueError, 'shared frozen object differs'),
            ('changed-retained', ValueError, 'retained shared frozen input changed'),
            ('changed-mode', ValueError, 'protected file kind/mode changed'),
            ('changed-symlink', ValueError, 'protected file kind/mode changed'),
            ('unregistered-existing', FileExistsError, None),
        )
        for name, expected_type, expected_message in faults:
            instance, recorder, target = actor(name)
            if name == 'unregistered-existing':
                target.parent.mkdir(parents=True)
                target.write_text(TEXT)
                target.chmod(0o644)
            else:
                same(instance.frozen(REVISION, MEMBER), TEXT, 'fault precondition did not retain original')
                if name == 'changed-offered':
                    recorder.offered = 'different virtual Git bytes\n'
                elif name == 'changed-retained':
                    target.write_text('different retained bytes\n')
                elif name == 'changed-mode':
                    target.chmod(0o600)
                else:
                    other = recorder.out / 'owned-symlink-destination'
                    other.write_text(TEXT)
                    other.chmod(0o644)
                    target.unlink()
                    target.symlink_to(other)
            before = dict(mode=stat.S_IMODE(target.lstat().st_mode), symlink=target.is_symlink(),
                          text=target.read_text(), registered=target in recorder.protected)
            error = None
            try:
                instance.frozen(REVISION, MEMBER)
            except BaseException as caught:
                error = caught
            need(type(error) is expected_type, name + ': corruption accepted or wrong refusal type')
            if expected_message is not None:
                same(str(error), expected_message, name + ': wrong causal refusal')
            expected_retained = 0 if name == 'unregistered-existing' else 1
            same([len(recorder.data['files']), len(recorder.protected)],
                 [expected_retained, expected_retained], name + ': refusal published a second/adopted object')
            same(dict(mode=stat.S_IMODE(target.lstat().st_mode), symlink=target.is_symlink(),
                      text=target.read_text(), registered=target in recorder.protected), before,
                 name + ': refusal repaired or rewrote fault evidence')
            report['cases'].append(dict(id=name, kind='expected-refusal', error=type(error).__name__,
                message=str(error).replace(str(out), '$OUTPUT'), fault=before,
                git_reads=len(recorder.git_calls), retained=expected_retained))
            save()
            positive('positive-after-' + name)
        need(report['process_attempts'] == report['factory_attempts'] == 0, 'unexpected process/factory attempt')
        need(not any(n.startswith('surface.compiler') for n in sys.modules), 'compiler was imported')
        need(args.draft.read_bytes() == draft_raw, 'draft source changed during pure controls')
        need(RECORDER.read_bytes() == recorder_raw, 'recorder source changed during pure controls')
        same([row['kind'] for row in report['cases']],
             ['positive', *[kind for _ in faults for kind in ('expected-refusal', 'positive')]], 'missing immediate positive')
        report.update(status='passed-pure-frozen-input-reuse-controls', positives=6, expected_refusals=5)
        save()
        print(json.dumps(dict(status=report['status'], optimization=sys.flags.optimize,
                              positives=6, expected_refusals=5, process_attempts=0, targets=0), sort_keys=True))
        return 0
    except BaseException as error:
        report.update(status='failed-pure-frozen-input-reuse-controls',
                      first_failure=dict(type=type(error).__name__, message=str(error)))
        save()
        raise
    finally:
        subprocess.Popen = original_popen


if __name__ == '__main__':
    raise SystemExit(main())
