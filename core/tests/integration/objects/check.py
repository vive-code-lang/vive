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
        names = ['make', 'sample', 'lookup', 'roundtrip', 'reserve']
        pairs = [a for n in names for a in (n, 'vive_' + n)]
        subprocess.run([NATIVE, 'export-many', SOURCE, root, *pairs], check=True)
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
        for name, inputs, expected in [('roundtrip', ['-13'], -13), ('reserve', ['-21', '80'], -21),
                                       ('reserve', ['14', str(2**64-1)], 14)]:
            ref = json.loads(subprocess.check_output([VIVE, 'run', SOURCE, name, *inputs]))
            assert ref['result'] == expected, ref
        invalid = root / 'invalid.vive'
        for declaration in ['record R repr C item:owner', 'record R align 3 item:u16',
                            'record R children:array<R,2>', 'type Bad = array<i16,0>']:
            invalid.write_text(declaration + '\n')
            assert subprocess.run([VIVE, 'check', invalid], capture_output=True).returncode == 1
    print('C layouts, typed entries, boxed values and sparse growth agree.')


if __name__ == '__main__':
    main()
