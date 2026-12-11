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


def export(source, root, names):
    pairs = [a for name in names for a in (name, 'vive_' + name)]
    subprocess.run([NATIVE, 'export-many', source, root, *pairs], check=True)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        export(SOURCE, root, ['reset', 'exchange_key', 'make', 'sample', 'stamp_row', 'lookup', 'fill_prefix', 'mark', 'roundtrip',
                              'reserve', 'copied_array', 'images', 'exchange_image', 'packet_page', 'row_patterns', 'descriptor_geometry'])
        storage = HERE / 'storage.vive'
        for source, entry in ((storage, 'loan_items'), (SOURCE, 'images'), (SOURCE, 'exchange_image')):
            report, = json.loads(subprocess.check_output([VIVE, 'coverage', source, entry]))['exports']
            proof = report['proofs']['sourceFramed']
            assert proof['status'] == 'proved', proof['firstUnsupported']
        cases = [('blank_samples', [0], 17), ('blank_samples', [1], 0), ('mixed_samples', [71], 71),
                 ('repeat_sample', [0, 0], 0), ('repeat_sample', [7, 0], 0),
                 ('loan_items', [1, 1, 1], 110), ('loan_items', [1, 1, 0], 10),
                 ('loan_items', [1, 3, 1], 3), ('loan_items', [3, 0, 1], 103),
                 ('repeat_sample', [9, 0x80000000], 0x80000000),
                 ('last_sample', [0], 0), ('last_sample', [0x80000000], 0x80000000),
                 ('trace_entry', [0, 1, 7], 10177), ('trace_entry', [2, 1, 7], 1217),
                 ('trace_entry', [0, 64, 7], 1647), ('trace_entry', [0, 9, 7], 109),
                 ('trace_entry', [0, 1, 9], 1019),
                 ('edit_entry', [], 31), ('edit_buffer', [], 0), ('chain', [7], 6), ('fan', [], 9),
                 ('edit_child', [0, 3], 10), ('edit_child', [0, 0], 0), ('edit_child', [1, 3], 7),
                 ('narrow_cell', [1, 0], 8), ('narrow_cell', [1, 1], None), ('narrow_cell', [2, 0], 1),
                 ('replace_twice', [7], 21787), ('assign_ids', [1], 1), ('assign_ids', [32], 3),
                 ('name_index', [], 1),
                 ('ordered_fields', [], 1),
                 ('resident_slot', [6], 6), ('resident_slot', [7], 7),
                 ('detached', [0], 33), ('detached', [1], 17), ('detached', [2], 17),
                 ('mark_sheet', [1], 10), ('mark_sheet', [2], None),
                 ('resident_fields', [0, 9], 3), ('resident_fields', [0, 0], 2), ('resident_fields', [1, 7], 0),
                 ('selected', [1], 28), ('selected', [2], None),
                 ('advance', [8], 9), ('advance', [7], 24), ('reuse_tag', [3], 28), ('reuse_tag', [0], 13),
                 ('nested', [1], 17), ('nested', [2], 7),
                 ('scale_rows', [117, 3], 239), ('scale_rows', [299, 3], 199),
                 ('update', [41, 1], 42), ('update', [2**64-1, 1], 2**64-1)]
        export(storage, root, dict.fromkeys(name for name, _, _ in cases))
        for proc, args, result in cases:
            ref = json.loads(subprocess.check_output([VIVE, 'run', storage, proc, *map(str, args)]))
            assert ref['result'] == result, ref
        generic = HERE / 'generic.vive'
        export(generic, root, ['probe'])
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
                                       ('images', ['0', '1'], 345), ('images', ['0', '0'], 45),
                                       ('images', ['1', '1'], 33), ('exchange_image', ['0'], 97),
                                       ('exchange_image', ['1'], 7),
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
                            'record R bins:array<range<1,99>,2>\nfn init() -> row:R\n  return R(..0)',
                            'record R item:box<word>\nfn init() -> row:R\n  return ..0',
                            'variant R = Full x:range<1,99> | Empty derive zero',
                            'fn bad() -> n:word = sizeof<view<bytes>>()',
                            'record R children:array<R,2>', 'type Bad = array<i16,0>',
                            'record Cell<T> repr C x:T\nrecord R members:slots<Cell<owner>>']:
            invalid.write_text(declaration + '\n')
            assert subprocess.run([VIVE, 'check', invalid], capture_output=True).returncode == 1, declaration
    print('C layouts, typed entries, boxed values and sparse growth agree.')


if __name__ == '__main__':
    main()
