"""Compare object and storage calls with Reference and a separate C caller."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check import CORE, GENERIC, HERE, NATIVE, SOURCE, STORAGE

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

STORAGE_CASES = {
    'blank_samples': [(0, 17), (1, 0)],
    'mixed_samples': [(71, 71)],
    'repeat_sample': [(0, 0, 0), (7, 0, 0), (9, 0x80000000, 0x80000000)],
    'loan_items': [(1, 1, 1, 110), (1, 1, 0, 10), (1, 3, 1, 3), (3, 0, 1, 103)],
    'last_sample': [(0, 0), (0x80000000, 0x80000000)],
    'trace_entry': [(0, 1, 7, 10177), (2, 1, 7, 1217), (0, 64, 7, 1647), (0, 9, 7, 109), (0, 1, 9, 1019)],
    'edit_entry': [(31,)],
    'edit_buffer': [(0,)],
    'chain': [(7, 6)],
    'fan': [(9,)],
    'edit_child': [(0, 3, 10), (0, 0, 0), (1, 3, 7)],
    'narrow_cell': [(1, 0, 8), (1, 1, None), (2, 0, 1)],
    'replace_twice': [(7, 21787)],
    'assign_ids': [(1, 1), (32, 3)],
    'resident_slot': [(6, 6), (7, 7)],
    'detached': [(0, 33), (1, 17), (2, 17)],
    'mark_sheet': [(1, 10), (2, None)],
    'resident_fields': [(0, 9, 3), (0, 0, 2), (1, 7, 0)],
    'selected_write': [(0, 2), (1, None)],
    'selected_operand': [(0, 18), (1, 0), (2, None)],
    'selected_shift': [(0, 2), (1, None)],
    'selected': [(1, 28), (2, None)],
    'advance': [(8, 9), (7, 24)],
    'reuse_tag': [(3, 28), (0, 13)],
    'nested': [(1, 17), (2, 7)],
    'scale_rows': [(117, 3, 239), (299, 3, 199)],
    'update': [(41, 1, 42), (2**64 - 1, 1, 2**64 - 1)],
}

PACKET_CASES = {
    'copied_array': [(7, 14)],
    'roundtrip': [(-13, -13)],
    'images': [(0, 1, 345), (0, 0, 45), (1, 1, 33)],
    'exchange_image': [(0, 97), (1, 7)],
    'reserve': [(-21, 80, -21), (14, 2**64 - 1, 14)],
}


def reference(source, cases):
    calls = [Call(name, tuple(args), result)
             for name, rows in cases.items() for *args, result in rows]
    check_calls(source, calls, CORE)


def export(source, root, names):
    pairs = [a for name in names for a in (name, 'vive_' + name)]
    subprocess.run([NATIVE, 'export-many', source, root, *pairs], check=True)


def export_deep_record(root):
    source = root / 'layers.vive'

    def layers(depth, extent, entry):
        source.write_text(
            'pub record Row0 repr C tag:range<1,5> derive copy forget\n'
            + ''.join(f'pub record Row{i} repr C item:Row{i-1}{extent} derive copy forget\n'
                      for i in range(1, depth + 1))
            + entry + '\n')

    layers(32_768, '', 'pub fn layered(root:&Row32768):word => 7')
    subprocess.run([NATIVE, 'export', source, 'layered', 'vive_layered'], stdout=subprocess.DEVNULL, check=True)
    layers(256, '[1]', 'pub fn layered(root:&Row256, rows:view<Row256>) -> out:Row256 => rows[0]')
    export(source, root, ['layered'])


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        export_deep_record(root)
        export(SOURCE, root, [*PACKET_CASES, 'reset', 'copy_bands', 'exchange_key', 'make', 'sample',
                              'stamp_row', 'lookup', 'fill_prefix', 'mark', 'packet_page',
                              'row_patterns', 'descriptor_geometry'])
        export(STORAGE, root, STORAGE_CASES)
        export(GENERIC, root, ['probe'])
        for name in ('name_index', 'ordered_fields'):
            source = HERE / f'{name}.vive'
            export(source, root, [name])
            reference(source, {name: [(1,)]})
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
    reference(STORAGE, STORAGE_CASES)
    reference(SOURCE, PACKET_CASES)
    print('C layouts, typed entries, boxed values and sparse growth agree.')


if __name__ == '__main__':
    main()
