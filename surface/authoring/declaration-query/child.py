"""Run the actual Surface CLI with measured declaration subprocesses only."""
import json
from pathlib import Path
import resource
import subprocess
import sys
import time
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'surface'))
from compiler import cli, core_interface


def main():
    mode, trace, *arguments = sys.argv[1:]
    assert mode in ('interpreted', 'compiled')
    stages = []

    def measured(command, **kwargs):
        original = [str(x) for x in command]
        command = original.copy()
        if mode == 'compiled':
            if command[1:] == ['build', 'Vive.Values.Declarations']:
                command = [command[0], 'build', 'declarations']
            elif command[1:4] == ['env', 'lean', '--run']:
                assert Path(command[4]) == ROOT / 'core/tools/declarations.lean'
                tail = command[5:]
                if tail and tail[0] == '--':
                    tail = tail[1:]
                command = [str(ROOT / 'core/.lake/build/bin/declarations'), *tail]
            else:
                raise AssertionError('unrecognized declaration stage')
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.perf_counter()
        result = subprocess.run(command, **kwargs)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        stages.append(dict(original=original, command=command, exit_code=result.returncode,
                           wall_seconds=time.perf_counter() - start,
                           user_seconds=after.ru_utime - before.ru_utime,
                           system_seconds=after.ru_stime - before.ru_stime,
                           stdout_bytes=len(result.stdout.encode()),
                           stderr_bytes=len(result.stderr.encode())))
        return result

    # Replace the module's subprocess reference, not subprocess.run globally.
    # Its existing query() still owns refresh/read locking and validation.
    core_interface.subprocess = SimpleNamespace(run=measured)
    try:
        return cli.main(arguments)
    finally:
        own = resource.getrusage(resource.RUSAGE_SELF)
        children = resource.getrusage(resource.RUSAGE_CHILDREN)
        usage = dict(user_seconds=own.ru_utime + children.ru_utime,
                     system_seconds=own.ru_stime + children.ru_stime,
                     max_process_rss_kib=max(own.ru_maxrss, children.ru_maxrss))
        Path(trace).write_text(json.dumps(dict(stages=stages, usage=usage), indent=2) + '\n')


if __name__ == '__main__':
    sys.exit(main())
