"""Check the accepted bytes, refusal prefix and private cursor values from the original qualification."""
import ctypes as C
import gzip
import random

from history import HERE
from pages import emit, shared

B, U = C.c_uint8, C.c_uint64
P, WORD = C.POINTER(B), C.POINTER(U)
SPAN = [P, C.c_size_t] * 3
MAX = (1 << 64) - 1


def guarded(cells, guard):
    storage = [(B * (len(c) + 16)).from_buffer_copy(guard * 8 + c + guard * 8) for c in cells]
    args = [arg for c, b in zip(cells, storage) for arg in (C.cast(C.byref(b, 8), P), len(c))]
    return storage, args


def array(text):
    return bytes(map(int, text.split(','))) if text != '-' else b''


def read_tapes(out, tools, cc, gcc):
    native, runtime = tools['selected']
    result = {}
    for mode in ('machine', 'adversarial'):
        src = HERE / 'conformance' / (mode + '.vive')
        tape = gzip.decompress((HERE / 'conformance' / (mode + '.txt.gz')).read_bytes()).decode().splitlines()
        names = sorted({line.split('|')[0] for line in tape})
        programs = {}
        for name in names:
            directory = out / (mode + '-' + name); directory.mkdir(exist_ok=True)
            unit = directory / (name + '.c')
            emit(native, src, name, unit, runtime.parent / 'std')
            programs[name] = []
            for compiler, label in ((cc, 'clang'), (gcc, 'gcc')):
                so = directory / (label + '.so'); shared(compiler, runtime, unit, so)
                fn = getattr(C.CDLL(str(so)), 'vive_' + name); fn.argtypes = SPAN + [U] * 5; fn.restype = C.c_bool
                programs[name].append(fn)
        counts = {'accepted': 0, 'refused': 0, 'changed_before_refusal': 0}
        for line in tape:
            name, inputs, status, _, outputs = line.split('|')
            values = [entry.split(':', 1)[1] for entry in inputs.split(';')]
            cells, words = list(map(array, values[:3])), list(map(int, values[3:]))
            expected = list(map(array, outputs.split(';'))); ok = status == '1'
            for fn in programs[name]:
                buffers, args = guarded(cells, b'\x9a')
                if bool(fn(*args, *words)) != ok or any(bytes(buf) != b'\x9a' * 8 + want + b'\x9a' * 8 for buf, want in zip(buffers, expected)):
                    raise ValueError((name, line))
            counts['accepted' if ok else 'refused'] += 1
            counts['changed_before_refusal'] += int(not ok and expected != cells)
        result[mode] = counts
    return result


def tagged_expected(cells, offsets, limit, cap):
    source, output, marks = map(bytearray, cells); p, o, m = offsets; status = 0
    while p + 2 <= len(source):
        tag = int.from_bytes(source[p:p + 2], 'little'); p += 2
        if o + 2 > len(output): break
        output[o:o + 2] = tag.to_bytes(2, 'big'); o += 2
        if cap == 99 and tag == 4:
            status = -1; break
        if (cap != 99 and tag > cap) or m >= len(marks): break
        marks[m] = tag & 255; m += 1
        if o >= limit:
            status = 1; break
    return status, [p, o, m], list(map(bytes, (source, output, marks)))


def tagged_words(out, tools, cc, gcc):
    src = HERE / 'conformance/tagged.vive'; funcs = []; public = []
    for role, compiler, label in [('parent', cc, 'parent'), ('selected', cc, 'selected'), ('selected', gcc, 'gcc')]:
        native, runtime = tools[role]
        unit = out / (label + '.c'); emit(native, src, 'tagged_words', unit, runtime.parent / 'std')
        with unit.open('a') as output:
            output.write('''\nint direct(const uint8_t *s, size_t ns, uint8_t *d, size_t nd, uint8_t *t, size_t nt,
           uint64_t *pos, uint64_t *out, uint64_t *marks, uint64_t limit, uint64_t cap) {
    return vv_p_1((vv_bytes){s, ns}, (vv_mutbytes){d, nd}, (vv_mutbytes){t, nt}, pos, out, marks, limit, cap);
}\n''')
        so = out / (label + '.so'); shared(compiler, runtime, unit, so)
        lib = C.CDLL(str(so))
        fn = lib.direct; fn.argtypes = SPAN + [WORD] * 3 + [U, U]; fn.restype = C.c_int; funcs.append(fn)
        root = lib.vive_tagged_words; root.argtypes = SPAN + [U, U, WORD, WORD, WORD]; root.restype = C.c_bool; public.append(root)
    rng = random.Random(233641); rows = []; counts = {}; late_faults = 0
    fmt = lambda data: ','.join(map(str, data)) or '-'
    for i in range(1080):
        n = rng.choice((1, 2, 3, 4, 5, 8, 16)); offsets = [0, 0, 0] if i % 2 == 0 else [rng.randrange(5) for _ in range(3)]
        p, o, m = offsets
        cells = [b'\x5a' * p + b''.join((1 + j % 7).to_bytes(2, 'little') for j in range(n)), b'\xab' * (o + n * 2), b'\xac' * (m + n)]
        k = rng.randrange(6)
        if k < 3: cells[k] = cells[k][:-1]
        if i % 49 == 0 and i % 2: offsets[i % 3] = MAX
        limit = rng.choice((0, o + 2 * n, o + 2 * n - 1, MAX)); cap = rng.choice((1, 3, 4, 99, MAX))
        status, progress, expected = tagged_expected(cells, offsets, limit, cap)
        for fn in funcs:
            buffers, args = guarded(cells, b'\xab'); words = [U(v) for v in offsets]
            if fn(*args, *(C.byref(v) for v in words), limit, cap) != status or [v.value for v in words] != progress or any(
                    bytes(b) != b'\xab' * 8 + want + b'\xab' * 8 for b, want in zip(buffers, expected)):
                raise ValueError((i, offsets, status, progress))
        counts[status] = counts.get(status, 0) + 1
        late_faults += int(status == -1 and progress[2] > offsets[2])
        if offsets == [0, 0, 0]:
            for root in public:
                buffers, args = guarded(cells, b'\xab'); result = [U(0) for _ in range(3)]
                accepted = root(*args, limit, cap, *(C.byref(v) for v in result))
                if bool(accepted) != (status >= 0) or (accepted and [v.value for v in result] != [status, progress[1], progress[2]]) or any(
                        bytes(b) != b'\xab' * 8 + want + b'\xab' * 8 for b, want in zip(buffers, expected)):
                    raise ValueError(('public', i, status, progress))
            values = ';'.join(['b:' + fmt(cells[0]), 'm:' + fmt(cells[1]), 'm:' + fmt(cells[2]), 'w:' + str(limit), 'w:' + str(cap)])
            output = '-' if status < 0 else fmt([status, progress[1], progress[2]])
            rows.append('|'.join(('tagged_words', values, 'fault' if status < 0 else '1', output, ';'.join(map(fmt, expected)))))
    tape = out / 'reference.txt'; tape.write_text('\n'.join(rows) + '\n')
    return dict(histories=1080, statuses=counts, faults_after_a_lap=late_faults, public_wrapper_histories=len(rows), reference_fixture_rows=len(rows))


def run(out, tools, cc, gcc):
    out.mkdir(parents=True, exist_ok=True)
    return dict(native=read_tapes(out, tools, cc, gcc), private_cursors=tagged_words(out, tools, cc, gcc))
