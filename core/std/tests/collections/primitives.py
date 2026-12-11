"""Exercise bit counts, shifts, sorting scratch, buffer growth, copies and word moves."""
import os

from check import CORE, HERE, MAX, check, replay


def bit_counts(root):
    lines = ['import ' + os.path.relpath(CORE / 'std/bit_count.vive', root),
             'proc main in x y ok - err -', '  set x 0', '  ctz y x', '  eq y 64 else bad']
    for shift in range(64):
        lines += [f'  shl x 1 {shift + 64}', '  ctz y x', f'  eq y {shift} else bad',
                  f'  shr y x {shift + 128}', '  eq y 1 else bad']
    for value in (0, 0xffffffff, MAX, 0xffffffff00000000, 0xabcdef0180000081):
        for entry, mask in (('bits_count_ones', MAX), ('bits_count_ones32', 0xffffffff)):
            lines += ['  drop y', f'  call {entry} {value} y else bad',
                      f'  eq y {(value & mask).bit_count()} else bad']
    return '\n'.join(lines + ['  cleanup', '  return ok', 'bad:', '  cleanup', '  return err', 'end', ''])


def primitives(programs):
    root = programs.work
    assert check(programs, 'bit-counts', bit_counts(root)) == 0
    for name, probe in [('radix', 'verify_sort'), ('scratch', 'verify')]:
        source = (HERE / (name + '.vive')).read_text()
        check(programs, name, source + f'  {probe}(0)?\n')
        check(programs, name + '-refused', source + f'  {probe}(1)?\n', ('--allocation-fails',))
    for name, births in [('copy', 2), ('grow', 1), ('move-word', 0)]:
        assert check(programs, name, (CORE / 'bench/collections' / (name + '.vive')).read_text()) == births
    print('Bit counts, shifts, radix, scratch, growth, overlapping copies and scalar moves passed')


if __name__ == '__main__':
    replay(primitives)
