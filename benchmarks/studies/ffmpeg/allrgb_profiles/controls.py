"""Compare Clang's loop treatments on the registered shipping AllRGB paint."""
import argparse
import ctypes
import json
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import WIRE, checked_call, source_tree
from run import profile

LOOPS = {
    'checked-pointer-loop': ('uint32_t', 'uint8_t *dst = a0.data + s3;', '*dst++'),
    'checked-pointer-loop64': ('uint64_t', 'uint8_t *dst = a0.data + s3;', '*dst++'),
    'checked-index-loop': ('uint32_t', 'uint64_t pos = s3;', 'a0.data[pos++]'),
    'checked-index-loop64': ('uint64_t', 'uint64_t pos = s3;', 'a0.data[pos++]'),
}

TREATMENTS = {
    'stock-O2': (),
    'checked-O3': (),
    'checked-O2-unroll4': (),
    **dict.fromkeys(LOOPS, ()),
    'checked-x32': ('s2',),
    'checked-pos32': ('s3',),
    'checked-xpos32': ('s2', 's3'),
}


def direct_witnesses(library):
    row = ctypes.CDLL(str(library)).vive_allrgb_row
    row.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint64]
    row.restype = ctypes.c_bool
    count = 0
    for y in (0, 1, 255, 256, 4095, 4096, (1 << 64) - 1):
        expected = bytes(value for x in range(4096) for value in (x & 255, y & 255, ((x >> 8) | (y >> 8 << 4)) & 255))
        for length in (0, 1, 2, 3, 255, 256, 257, 4095, 4096, 12286, 12287, 12288, 12289):
            data = ctypes.create_string_buffer(b'\xa5' * 12293, 12293)
            ok = row(ctypes.addressof(data) + 2, length, y)
            written = min(length, 12288) if y < 4096 else 0
            output = b'\xa5' * 2 + expected[:written] + b'\xa5' * (12291 - written)
            if ok != (y < 4096 and length >= 12288) or data.raw != output:
                raise ValueError((y, length))
            count += 1
    for length in (0, 1, 12288):
        if row(None, length, 0):
            raise ValueError(('null', length))
        count += 1
    return count


def rebuild(role, actors, out):
    base = actors / ('stock' if role == 'stock-O2' else 'after')
    receipt = json.loads((base / 'build.json').read_text())
    sdk, cc = Path(receipt['configuration']['sdk']), receipt['configuration']['cc']
    program = out / 'registered'
    link = receipt['commands'][-1]['argv'].copy()
    link[link.index('-o') + 1] = str(program)
    calls = []
    checks = 0
    if role == 'stock-O2':
        source, member = source_tree(sdk), out / 'vsrc_testsrc.o'
        values = {'cc': cc, 'include': source / 'libavfilter', 'source': source, 'member': member, 'overlay': source}
        command = [s.format_map(values) for s in WIRE['consumer'] if s != '-DCONFIG_LIBVIVE_TESTSRC_COLORS=1']
        command[command.index('-O3')] = '-O2'
        calls.append(checked_call(command, sdk))
        old = sdk / 'libavfilter/libavfilter.a'
    else:
        member = out / 'allrgb_row.o'
        command = next(c['argv'].copy() for c in receipt['commands'] if '-c' in c['argv'] and c['argv'][-1] == str(base / member.name))
        command[command.index('-o') + 1] = str(member)
        if role == 'checked-O3':
            command[command.index('-O2')] = '-O3'
        elif role == 'checked-O2-unroll4':
            command[1:1] = ['-mllvm', '-unroll-count=4']
        else:
            at = command.index('-c') + 1
            source = Path(command[at]).read_text()
            if role in LOOPS:
                index, cursor, destination = LOOPS[role]
                start = source.index('\nL6_bounded_6:')
                end = source.index('\n#endif', start)
                loop = f"""
L6_bounded_6: {{
  {cursor}
  for ({index} x = ({index})s2; x < 4096; ++x) {{
    {destination} = (uint8_t)x;
    {destination} = (uint8_t)s5;
    {destination} = (uint8_t)((x >> 8) | s7);
  }}
  goto L18;
}}"""
                source = source[:start] + loop + source[end:]
            for name in TREATMENTS[role]:
                source = source.replace('uint64_t ' + name + ';', 'uint32_t ' + name + ';', 1)
            command[at] = str(out / 'allrgb_row.c')
            Path(command[at]).write_text(source)
        calls.append(checked_call(command))
        library = out / 'row.so'
        calls.append(checked_call([cc, '-shared', member, '-o', library]))
        checks = direct_witnesses(library)
        old = base / 'libvive_testsrc_colors.a'
    replacement = out / old.name
    shutil.copyfile(old, replacement)
    calls.append(checked_call(['ar', 'rcs', replacement, member]))
    link[link.index(str(old))] = str(replacement)
    calls.append(checked_call(link, sdk))
    return program, calls, checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, required=True, help='prepared shipping paint cache containing stock and after')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--all', action='store_true', help='also compare optimization levels and the two induction-variable widths')
    args = parser.parse_args()
    roles = TREATMENTS if args.all else ('checked-pointer-loop64',)
    rows = []
    for role in roles:
        out = args.artifacts.resolve() / role
        out.mkdir(parents=True, exist_ok=True)
        image, calls, checks = rebuild(role, args.cache.resolve() / 'actors', out)
        key = {'program': role, 'role': role, 'filter': 'allrgb', 'region': 'paint'}
        result = profile(key, image, out, ['taskset', '-c', str(args.cpu)] if args.cpu is not None else [])
        rows.append({'role': role, 'direct_checks': checks, 'commands': calls, 'profile': result})
    (args.artifacts / 'report.json').write_text(json.dumps(rows, indent=2) + '\n')
    print(json.dumps(rows))


if __name__ == '__main__':
    main()
