"""Generate a consumer that sends several checked callers through the same weave."""
import argparse
from pathlib import Path


def build(source, count, ordinary):
    if ordinary:
        worker = 'import storage'
        caller = (' n:word first:word left:word right:word cap:word result?:word ok = result err =\n'
                  '  add result n first\n  return ok\nend\n')
    else:
        worker, caller = source.split('proc run in', 1)
    procs = [worker]
    for i in range(count):
        procs.append(f'private proc relay{i} in' + caller)
    procs.append('proc run in n:word first:word left:word right:word cap:word out?:word ok = out err =')
    for i in range(count):
        if i:
            procs.append('  drop out')
        procs.append(f'  call relay{i} n first left right cap out else refused')
    procs.extend(['  return ok', 'refused:', '  return err', 'end'])
    return '\n'.join(procs) + '\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('count', type=int)
    parser.add_argument('out', type=Path)
    parser.add_argument('--ordinary', action='store_true', help='use procedures without clamped calls')
    parser.add_argument('--source', type=Path, default=Path(__file__).with_name('weave.vive'))
    args = parser.parse_args()
    args.out.write_text(build(args.source.read_text(), args.count, args.ordinary))
