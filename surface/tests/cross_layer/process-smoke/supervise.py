"""Owned outer75s supervisor; Root execution selection is required before effects."""
import argparse
import os
from pathlib import Path
import sys
import traceback
import types

HERE = Path(__file__).resolve().parent


def load(path, name):
    if path.is_symlink() or path.resolve(strict=True) != path:
        raise ValueError('noncanonical owned source')
    module = types.ModuleType(name)
    module.__file__ = str(path)
    exec(compile(path.read_bytes(), str(path), 'exec'), module.__dict__)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    s = load(HERE / 'support.py', '_outer_smoke_support')
    inputs = s.Inputs(args.root, args.revision)  # Explicit SIGCHLD/subreaper initialization in THIS supervisor, too.
    research = args.root / '.local/object-model-research'
    out = args.out
    s.need(research.resolve(strict=True) == research and out.parent == research
           and out.name.startswith('linux-process-smoke-') and not os.path.lexists(out), 'fresh owned output required')
    out.mkdir(mode=0o700)
    report = dict(schema='linux-process-smoke-supervisor/1', status='preparing', revision=args.revision,
                  initialization=inputs.initialization, supervisor_pid=os.getpid(), first_failure=None,
                  runner_limit_seconds=75, failure_cleanup_allowance_seconds=10,
                  provenance_commands=inputs.git_commands, counts_scope='One supervised runner +6 case helper calls/8 children; provenance Git commands reported separately.')
    save = lambda: s.save(out / 'outer.json', report)
    try:
        for name in ('support.py', 'check.py', 'supervise.py'):
            inputs.keep(HERE / name)
        helper = s.load_code(inputs.root / s.HELPER_PATH, '_outer_reviewed_linux_helper', s.HELPER_BLOB)
        argv = [inputs.selection['interpreter']['logical'], '-I', '-B', '-S', str(HERE / 'check.py'),
                '--root', str(args.root), '--revision', args.revision, '--out', str(out)]
        report.update(status='running', argv=argv, environment=s.ENV, source_inputs=list(inputs.records.values()))
        save()
        result, error = None, None
        try:
            result = helper.run_process(argv, cwd=args.root, env=s.ENV, binary=True, timeout=75)
        except BaseException as caught:
            error = caught
        actual = result if result is not None else error
        for key in ('stdout', 'stderr'):
            value = getattr(actual, key, None)
            if type(value) is bytes:
                path = out / ('runner.' + key + '.bin')
                path.write_bytes(value)
                report[key] = s.fact(path)
        report['runner_result'] = dict(returncode=result.returncode if result else None,
            error=None if error is None else dict(type=type(error).__name__, message=str(error)))
        save()
        s.need(error is None and result.returncode == 0, 'runner failed or exceeded75s')
        s.need(result.stdout == b'passed-six-finite-Linux-smokes\n' and result.stderr == b'', 'unexpected complete runner streams')
        runner = s.decode(s.raw_file(out / 'report.json'))
        s.need(runner['status'] == 'passed-six-finite-Linux-smokes' and runner['first_failure'] is None
               and len(runner['cases']) == runner['cases_passed'] == 6
               and all(row['status'] == 'passed-selected-smoke' for row in runner['cases']), 'incomplete runner')
        checker = load(HERE / 'check.py', '_cleanup_owner')
        s.need(not checker.own_children(), 'supervisor has unexpected adopted children')
        inputs.guard()
        report['status'] = 'passed-six-finite-Linux-smokes-and-supervision'
    except BaseException as error:
        report['status'] = 'failed'
        if report['first_failure'] is None:
            report['first_failure'] = dict(type=type(error).__name__, message=str(error), traceback=traceback.format_exc())
        save()
        checker = load(HERE / 'check.py', '_failure_cleanup_owner')
        # Kernel-owned exact child discovery only. NO signal to metadata PIDs,
        # old groups, or unknown children; finite source fallbacks are awaited.
        report['failure_cleanup'] = checker.reap_owned(10)
    save()
    print(report['status'])
    return 0 if report['status'] == 'passed-six-finite-Linux-smokes-and-supervision' else 1


if __name__ == '__main__':
    raise SystemExit(main())
