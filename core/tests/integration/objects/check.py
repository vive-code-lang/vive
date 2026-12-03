"""Compile an independent C packet and call the generated object ABI."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'packets.vive'


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        names = ['make', 'sample', 'lookup', 'mark', 'roundtrip', 'reserve', 'copied_array']
        pairs = [a for n in names for a in (n, 'vive_' + n)]
        subprocess.run([NATIVE, 'export-many', SOURCE, root, *pairs], check=True)
        storage = HERE / 'storage.vive'
        subprocess.run([NATIVE, 'export-many', storage, root, 'chain', 'vive_chain',
                        'edit_buffer', 'vive_edit_buffer', 'fan', 'vive_fan', 'update', 'vive_update', 'edit_entry', 'vive_edit_entry',
                        'replace_twice', 'vive_replace_twice', 'scale_rows', 'vive_scale_rows'], check=True)
        for proc, args, result in [('edit_entry', [], 31), ('edit_buffer', [], 0), ('chain', [7], 6), ('fan', [], 9), ('replace_twice', [7], 21787),
                                   ('scale_rows', [117, 3], 239), ('scale_rows', [299, 3], 199),
                                   ('update', [41, 1], 42), ('update', [2**64-1, 1], 2**64-1)]:
            ref = json.loads(subprocess.check_output([VIVE, 'run', storage, proc, *map(str, args)]))
            assert ref['result'] == result, ref
        generic = HERE / 'generic.vive'
        subprocess.run([NATIVE, 'export-many', generic, root, 'probe', 'vive_probe'], check=True)
        local = subprocess.check_output([NATIVE, 'export-local', SOURCE,
                                         'owners', 'vive_first', 'owners', 'vive_second'], text=True)
        (root / 'owners.c').write_text(local + """
bool through_owners(uint64_t x, uint64_t *out) {
    uint64_t first;
    return vive_first(x, &first) && vive_second(first, out);
}
""")
        exe = root / 'client'
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-I', root, '-I', CORE / 'runtime',
                        HERE / 'client.c', *sorted(root.glob('*.c')), '-o', exe], check=True)
        subprocess.run([exe], check=True)
        for name, inputs, expected in [('copied_array', ['7'], 14), ('roundtrip', ['-13'], -13),
                                       ('reserve', ['-21', '80'], -21),
                                       ('reserve', ['14', str(2**64-1)], 14)]:
            ref = json.loads(subprocess.check_output([VIVE, 'run', SOURCE, name, *inputs]))
            assert ref['result'] == expected, ref
        invalid = root / 'invalid.vive'
        for old, new in [('cells<owner,i16>', 'cells<i16,owner>'),
                         ('accepts<u8>', 'accepts<owner>'), ('visit<u16>', 'visit<owner>')]:
            invalid.write_text(generic.read_text().replace(old, new))
            error = subprocess.run([VIVE, 'check', invalid], capture_output=True, text=True)
            assert error.returncode == 1 and "'owner' has no C object representation" in error.stderr, error.stderr
        for declaration in ['record R repr C item:owner', 'record R align 3 item:u16',
                            'record R children:array<R,2>', 'type Bad = array<i16,0>',
                            'record Cell<T> repr C x:T\nrecord R members:slots<Cell<owner>>']:
            invalid.write_text(declaration + '\n')
            assert subprocess.run([VIVE, 'check', invalid], capture_output=True).returncode == 1
    print('C layouts, typed entries, boxed values and sparse growth agree.')


if __name__ == '__main__':
    main()
