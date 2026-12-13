"""Measure peak RSS of native exports with a callback after the last host read."""
import argparse
import os
import platform
from pathlib import Path
from statistics import median
import tempfile

ROOT = Path(__file__).resolve().parents[4]
FIXTURES = ROOT / 'core/tests/integration/checked_optimizer'


def program(width):
    slots = ' '.join(f'r{i}:slice<Row>' for i in range(width))
    fields = ''.join(f'  field r{i} group Group.rows\n' for i in range(width))
    return f"""import member_fields (Payload as Detail, Row, Group)
extern c proc touch = touch_cache in key:word ok = err =
pub proc wide in val group:Group val key:word result?:word ok = result err =
  locals {slots}
{fields}  len result r{width - 1}
  call touch key -> done done
done:
  return ok
end
"""


def peak(argv):
    pid = os.posix_spawn(argv[0], argv, os.environ)
    _, status, usage = os.wait4(pid, 0)
    if status:
        raise RuntimeError(f'{argv[0]} exited with {os.waitstatus_to_exitcode(status)}')
    return usage.ru_maxrss / (1048576 if platform.system() == 'Darwin' else 1024)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', type=Path)
    args = parser.parse_args()
    print('slots preserving_MiB invalidating_MiB')
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work/'member_fields.vive').write_bytes((FIXTURES/'member_fields.vive').read_bytes())
        invalidating = FIXTURES/'members.c-host'
        preserving = work/'preserving.c-host'
        preserving.write_text(invalidating.read_text()+'\npreserves touch_cache\n')
        source = work/'wide.vive'
        cmd = [args.compiler.resolve(), 'export-many', source, work, 'wide', 'vive_wide',
               '--trust-foreign-module', source, '--c-host']
        for n in (1024, 2048, 4096):
            source.write_text(program(n))
            samples = {preserving: [], invalidating: []}
            for i in range(3):
                for binding in samples if i % 2 else reversed(samples):
                    samples[binding].append(peak([*cmd, binding]))
            print(n, *(round(median(s), 1) for s in samples.values()))


if __name__ == '__main__':
    main()
