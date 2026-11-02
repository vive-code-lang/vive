"""Isolate the guarded byte copy lost between the two frozen compiler selections."""
import ctypes
from pathlib import Path
import subprocess

from benchmarks.studies.core.resources.issuer import elf

HERE = Path(__file__).resolve().parent
PACKET = 'wavpack/wv_file_packet_prefix'


def restore_copy(before, after):
    guarded = next(line for line in before.splitlines() if ' { vv_copy_disjoint(' in line)
    label, branches = guarded.split(': ', 1)
    _, fallback = branches.split('} ', 1)
    plain = f'{label}: {fallback}'
    if after.splitlines().count(plain) != 1:
        raise ValueError('select the frozen pre- and post-unification issuers for the copy-guard control')
    return after.replace(plain + '\n', guarded + '\n', 1)


def check_packet(obj, cc):
    image = obj.with_suffix('.so')
    subprocess.run([cc, '-shared', obj, '-o', image], check=True)
    call = ctypes.CDLL(str(image)).vive_wv_file_packet_prefix
    pointer = ctypes.POINTER(ctypes.c_uint8)
    call.argtypes = [pointer, ctypes.c_size_t, pointer, ctypes.c_size_t, ctypes.c_uint64]
    call.restype = ctypes.c_bool
    header = (ctypes.c_uint8 * 33)(*range(33))
    checked = 0
    for length in (0, 1, 31, 32, 33):
        for capacity in (0, 15, 31, 32, 33, 63, 95, 128):
            for payload in sorted({0, 1, 16, max(0, capacity - 32), max(0, capacity - 31), 2**64 - 1}):
                dst = (ctypes.c_uint8 * (capacity + 1))(*([0xcd] * (capacity + 1)))
                accepted = length == 32 and capacity >= 32 and payload <= capacity - 32
                expected = (bytes(header[:32]) if accepted else b'') + bytes([0xcd]) * (len(dst) - 32 * accepted)
                if call(header, length, dst, capacity, payload) != accepted or bytes(dst) != expected:
                    raise ValueError(f'{obj} changed packet contents or status at {(length, capacity, payload)}')
                checked += 1
    high = ctypes.cast(ctypes.c_void_p(ctypes.c_size_t(-1).value - 16), pointer)
    offset = ctypes.cast(ctypes.byref(header, 1), pointer)
    for src, dst in [(header, header), (header, offset), (None, header), (header, None), (high, header), (header, high)]:
        if call(src, 32, dst, 32, 0) or bytes(header) != bytes(range(33)):
            raise ValueError(f'{obj} accepted overlapping or invalid storage')
        checked += 1
    return checked


def packet_entries(guarded):
    checks = """  if (!vv_byte_range_valid(p0, n0)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p1, n1)) return false;
  if (!vv_byte_range_valid(p1, n1)) return false;"""
    opened = """  vv_addr_range src, dst;
  if (!vv_addr_range_open(&src, p0, n0) || !vv_addr_range_open(&dst, p1, n1) ||
      vv_addr_ranges_overlap(src, dst)) return false;"""
    shape = "  if (n0 != 32 || n1 < 32 || x2 > n1 - 32) return false;\n"
    if guarded.count(checks) != 1:
        raise ValueError('the frozen packet-prefix public entry is required for the admission controls')
    return {arm: guarded.replace(checks, code, 1) for arm, code in
            [('shape-first', shape + checks), ('opened-ranges', opened), ('shape-first-opened', shape + opened)]}


def measure(products, before_core, after_core, out, cc, cxx, rustc):
    out.mkdir()
    report = {}
    for name in (PACKET, 'html/checked'):
        stem = Path(name).name
        units = {side: (products / side / 'products' / name).with_suffix('.c') for side in ('before', 'after')}
        observations, text = {}, {}
        sources = {side: unit.read_text() for side, unit in units.items()}
        sources['copy-guard'] = restore_copy(sources['before'], sources['after'])
        if name == PACKET:
            sources.update(packet_entries(sources['copy-guard']))
        for side, content in sources.items():
            core = before_core if side == 'before' else after_core
            folder = out / name / side
            folder.mkdir(parents=True)
            source = folder / (stem + '.c')
            source.write_text(content)
            obj = source.with_suffix('.o')
            unit = units['before' if side == 'before' else 'after']
            flags = ['-include', unit.with_name('wv_file_exports.h')] if name == PACKET else []
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', *flags, '-I', core / 'runtime', '-c', source, '-o', obj], check=True)
            raw = folder / 'text.bin'
            subprocess.run(['objcopy', '-O', 'binary', '--only-section=.text', obj, raw], check=True)
            text[side] = raw.read_bytes()
            observations[side] = elf(obj)
            if side in units and observations[side]['text_bytes'] != elf(units[side].with_suffix('.o'))['text_bytes']:
                raise ValueError(f'{name} nominal rebuild differs from the registered product')
            if name == PACKET:
                observations[side]['checked_frames'] = check_packet(obj, cc)
        if name == PACKET:
            for arm, command in [('cpp', [cxx, '-std=c++17', '-O2', '-fPIC', '-c', HERE / 'packet_prefix.cpp']),
                                 ('rust', [rustc, '--edition=2021', '--crate-type=lib', '--emit=obj', '-Copt-level=2', '-Cpanic=abort', HERE / 'packet_prefix.rs'])]:
                obj = out / name / (arm + '.o')
                subprocess.run([*command, '-o', obj], check=True)
                observations[arm] = {**elf(obj), 'checked_frames': check_packet(obj, cc)}
        report[name] = dict(arms=observations, restored_text_identical_to_before=text['copy-guard'] == text['before'])
    return dict(compilers={name: subprocess.check_output([tool, '--version'], text=True).splitlines()[0]
                           for name, tool in [('cc', cc), ('cxx', cxx), ('rustc', rustc)]}, products=report)
