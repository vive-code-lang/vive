"""Exercise fixed extents on joined branches, changed witnesses and mutating refusals."""
import argparse
import ctypes as C
import itertools
from pathlib import Path
import random
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
HERE = CORE / "bench/optimizer/fixed-byte-bounds"
MAX = 2**64 - 1
SENTINEL = 0xface879abc218567

def cases():
    rng = random.Random(581)
    for name,n,mode,value in itertools.product(("fields","joined","clobbered","threshold","projected"),
                                               (0,1,2,5,7,8,9,10,16,32),(0,1,7,MAX),(0,255,65535,65536,MAX)):
        original = rng.randbytes(n)
        after = bytearray(original)
        out = None
        if name == "fields":
            if n:
                after[0] = 93
                if n < 9:
                    out = n
                elif value < 65536:
                    out = int.from_bytes(after[1:9],"little")
                    after[2:4] = value.to_bytes(2,"big")
        elif name == "threshold":
            out = int.from_bytes(after[5:8],"big") if n >= 8 else value
        elif name == "projected":
            if n == 8:
                out = after[7]
                if mode < n:
                    after[mode] = value if value <= 255 else 121
                    if value <= 255:
                        out = after[7]
        elif n >= 8:
            out = int.from_bytes(after[:8],"big" if name == "joined" else "little")
        yield name,original,mode,value,out,bytes(after)

def suffix_cases():
    rng = random.Random(981)
    for name,n,mode,value in itertools.product(("last_field","tail_bypass","joined_margin","overwritten_tail"),
            (0,1,2,3,4,7,8,9,16,17),(0,1),(0,1,2**24-1,2**24,MAX)):
        data = rng.randbytes(n)
        out = None
        after = data
        if name == "last_field" and n >= 3 and value < 2**24:
            after = data[:-3] + value.to_bytes(3,"big")
            out = value
        elif name == "tail_bypass" and n >= 8:
            out = int.from_bytes(data[-8:],"little")
        elif name == "joined_margin" and mode and n >= 8:
            out = int.from_bytes(data[n-8:n-4],"little")
        elif name == "overwritten_tail" and n >= 8 and value + 8 <= n:
            out = int.from_bytes(data[value:value+8],"little")
        yield name,data,mode,value,out,after

def word_cases():
    rng = random.Random(847)
    for mode,value in itertools.product((0,1,2), (0, 2**32-1, 2**32+7, MAX)):
        argument = value & (2**32-1) if mode == 0 else value
        yield "word_call_operand",b"",mode,value,(argument+1) & MAX,b""
    for name,n,mode,value in itertools.product(("word_octet","word_field","word_bypass","word_call","word_24"),
            (0,1,2,3,4,7,12),(0,1,2,3,MAX),(0,17,255,256,65535,65536,2**24-1,2**24,MAX)):
        original = rng.randbytes(n)
        after = bytearray(original)
        out = value
        if name == "word_24":
            if value < 2**24:
                if mode+3 > n:
                    out = None
                else:
                    after[mode:mode+3] = value.to_bytes(3,"little")
        elif not n:
            out = None
        else:
            after[0] = 93
            if name == "word_field" and value <= 65535:
                if n < 3:
                    out = None
                else:
                    after[1:3] = value.to_bytes(2,"big")
            elif (name == "word_octet" and (value == 255 if mode == 0 else value <= 255) or
                  name == "word_bypass" and (mode == 3 or value <= 255)):
                if mode >= n or value > 255:
                    out = None
                else:
                    after[mode] = value
            elif name == "word_call":
                out = None
                if value <= 255 and mode == 1 and n >= 2:
                    after[1] = out = 17
        yield name,original,mode,value,out,bytes(after)

    for n, mode, value in itertools.product((0, 1, 2, 3), (0, 1), (0, 255, 256, 65535, MAX)):
        original = rng.randbytes(n)
        after = bytearray(original)
        out = None
        if n:
            after[0] = value & 255
            if mode == 0:
                out = after[0]
            elif n >= 2 and value <= 255:
                after[1] = out = value
        yield "word_defined",original,mode,value,out,bytes(after)

    for n, count, seed in itertools.product((0,3,4,7,8,11,12,15,16,17), (0,1,2,4,5), (0,1,2,3,MAX)):
        original = rng.randbytes(n)
        after = bytearray(original)
        total = 0
        for i in range(count):
            offset = 4 * ((i + seed) & 3)
            if offset + 4 > n:
                total = None
                break
            total ^= int.from_bytes(after[offset:offset+4],"big")
            after[0] = total & 255
        yield "indexed_lanes",original,count,seed,total,bytes(after)

    for n, count, stop in itertools.product((0,1,2,4,8), (0,1,2,4,9), (0,1,3,255,MAX)):
        original = (bytes((0,2,255,254))*2)[:n]
        for name in ("called_lanes","called_cursor"):
            after = bytearray(original)
            total = at = 0
            for _ in range(count):
                if at >= n:
                    total = None
                    break
                if name == "called_lanes":
                    after[at] = changed = (after[at]+1) & 255
                else:
                    after[at] ^= 255
                    changed = at+1
                total += after[at]
                if changed == stop:
                    total = None
                    break
                at += 1 if name == "called_lanes" else 2
            yield name,original,count,stop,total,bytes(after)

    for n, count, seed in itertools.product((0,2,3,5,6,14,15,17,18), (0,1,2,4,8), (0,1,4,5,MAX)):
        data = rng.randbytes(n)
        total = 0
        for i in range(count):
            offset = 3 * ((seed + i) & 5) + 1
            if offset + 2 > n:
                total = None
                break
            total += int.from_bytes(data[offset:offset+2],"big")
        yield "lookup_sum",data,count,seed,total,data

    for n,offset,seed in itertools.product((0,2,3,4,7,8), (0,1,3,MAX), (0,0x10000000f,MAX)):
        data = rng.randbytes(n)
        result = int.from_bytes(data[offset:offset+3],"big") if offset+3 <= n else seed >> 32
        yield "read_or_high",data,offset,seed,result,data

    for n,rounds,seed in itertools.product((0,4,7,8,11), (0,1,3,32), (0,0x100000003,MAX)):
        data = rng.randbytes(n)
        result = None
        if n >= 8:
            a, b = int.from_bytes(data[:4],"big"), int.from_bytes(data[4:8],"little")
            for _ in range(rounds):
                b = (b + ((a << 5) ^ (a >> 7))) & 0xffffffff
                a = (a + (b ^ seed)) & 0xffffffff
            result = (a+b) & 0xffffffff
        yield "mix_words",data,rounds,seed,result,data

def mixed_accesses():
    data = bytes([0, 47, 128, 255])
    for index, mode in itertools.product((0, 1, 3, 4, MAX), (0, 1, 7, MAX)):
        value = None
        if index < len(data):
            x = data[index]
            tail = (x & 15) if mode == 0 else x >> 4 if mode == 1 else x ^ mode
            value = ((x & 15) + (mode & 15) + (x >> 4) + tail) & MAX
        yield "dispatch_fields", data, index, mode, value, data

    header = bytes.fromhex("d7 a9 8b 6d 1e 47 0c 93 ea")
    for size, offset, order in itertools.product(range(4, 10), (0, 1, MAX), (0, 1)):
        data = header[:size]
        value = None
        if offset + 8 <= size:
            source = int.from_bytes(data[offset:offset+8], "big" if order else "little")
            value = (source >> 12) & 255
        yield "header_field", data, offset, order, value, data
        raw = int.from_bytes(data[offset:offset+8], "big") if offset+8 <= size else None
        field = None if raw is None else (raw >> 12) & 255
        yield "header_through_calls", data, offset, order, field, data
        yield "header_full_exit", data, offset, order, raw if order else field, data

    for size, offset, count in itertools.product((3, 12, 31, 32), (0, 1, 16, MAX), (0, 1, 4)):
        data = bytes(range(size))
        after = bytearray(data)
        written = 4 * count
        for pos in range(0, written, 4):
            right = offset + pos
            if right + 4 > size:
                written = None
                break
            after[pos:pos+4] = data[pos+2:pos+4] + data[right+2:right+4]
        yield "join_tags", data, offset, count, written, bytes(after)

    data = bytes(range(1, 7))
    for name in ("kept", "retained", "changed", "joined", "widths"):
        for size, index, value in itertools.product((0, 1, 3, 6), (0, 2, MAX), (1, 5, 256, MAX)):
            before = data[:size]
            after = bytearray(before)
            out = None
            if name == "widths":
                if index + 2 <= size and value <= 255:
                    after[index] = value
                    if index + 4 <= size:
                        out = int.from_bytes(after[index:index + 4], "little")
            elif index < size:
                offset = value if name == "changed" else index
                if offset < size:
                    out = before[offset]
            yield name, before, index, value, out, bytes(after)


    data = bytes(range(24))
    for size, index, mode in itertools.product((4, 8, 11, 12, 16, 24), (0, 1, 4, MAX), (0, 1, 2)):
        room = size - index
        entered = room >= 12 if mode == 0 else room == 8
        width = 8 if mode == 2 else 4
        field = data[index+4:index+4+width]
        out = int.from_bytes(field, "little") if entered and 4+width <= room else None
        yield "record_margin", data[:size], index, mode, out, data[:size]
        width = (2, 4, 8)[mode]
        out = int.from_bytes(data[index:index+width], "little") if width <= room else None
        yield "record_field", data[:size], index, mode, out, data[:size]

    for name in ("record_copy_join", "record_mixed_join", "selected_copies", "copied_call", "loop_snapshot", "joined_literals"):
        for size, index, tag in itertools.product((0, 3, 4, 12), (0, 1, 4, MAX), (0, 2, 8)):
            if name == "selected_copies":
                offset = index if tag == 0 else tag
                out = data[offset] if offset < size else None
            elif name == "joined_literals":
                offset = 1 if tag == 0 else 2
                out = data[offset] if offset < size else None
            elif name == "copied_call":
                out = data[tag] if index < size and tag < size else None
            elif name == "loop_snapshot":
                offset = (index + max(0, tag - 1)) & MAX
                out = data[offset] if offset < size else None
            else:
                room = size - index
                guard = tag if name == "record_mixed_join" and tag else room
                out = int.from_bytes(data[index:index+4], "little") if guard >= 4 and room >= 4 else None
            yield name, data[:size], index, tag, out, data[:size]

    for size, index, middle in itertools.product((0, 11, 12, 16, 24), (0, 1, 4, MAX), (0, 4, 5, 8, 16, MAX)):
        fits = index + 4 <= middle and middle + 8 <= size
        out = int.from_bytes(data[index+4:index+12], "little") if fits else None
        yield "chained_field", data[:size], index, middle, out, data[:size]

    for size, index, required in itertools.product((0, 7, 8, 16), (0, 2, MAX), (4, 8, 10, MAX)):
        out = int.from_bytes(data[index:index+8], "little") if 8 <= required <= size-index else None
        yield "register_guard", data[:size], index, required, out, data[:size]
    large = bytes(range(256)) * 16
    for count in (0, 4088, 4089):
        out = int.from_bytes(large[count:count+8], "little") if count+8 <= len(large) else None
        yield "weakening_loop", large, 0, count, out, large


def borrowed_accesses():
    header = bytes.fromhex("d7 a9 8b 6d 1e 47 0c 93 ea")
    for size, offset, mode in itertools.product((7, 8, 9), (0, 1, MAX), (0, 1, 2, MAX)):
        data = header[:size]
        raw = int.from_bytes(data[offset:offset+8], "big") if offset + 8 <= size else None
        field = None if raw is None else ((raw >> 12) & 255) ^ mode
        selected = None if raw is None or mode == 2 else (raw if mode == 0 else mode)
        yield "borrowed_header", data, offset, mode, field, data
        yield "borrowed_call", data, offset, mode, None if raw is None else (raw >> 12) & 255, data
        yield "borrowed_copy", data, offset, mode, None if raw is None else raw ^ mode, data
        yield "borrowed_result", data, offset, mode, selected, data
        yield "borrowed_join", data, offset, mode, None if raw is None else (mode or raw), data


def rust_readers(core, work, fixture):
    exporter = core / "tools/rust_host.py"
    names = dict.fromkeys(row[0] for row in mixed_accesses())
    names["banked"] = None
    entries = [arg for name in names for arg in (fixture, name, work / (name + ".rs"))]
    subprocess.run([exporter, "export-many", *entries], check=True)
    modules = [f"pub mod {name};" for name in names]
    calls = []
    for name, data, index, value, out, _ in mixed_accesses():
        expected = "None" if out is None else f"Some({out})"
        calls.append(f"assert_eq!(readers::{name}::evaluate(&mut {list(data)}, {index}, {value}), {expected});")
    calls.append("for x in [0, 23, u64::MAX] { assert_eq!(readers::banked::evaluate(x), Some(x)); }")
    source = work / "readers.rs"
    source.write_text("\n".join(modules))
    library = work / "libreaders.rlib"
    subprocess.run([core / "tools/rust_host.py", "rustc", "--edition=2021", "-O",
                    "--crate-type=rlib", source, "-o", library], check=True)
    caller = work / "caller.rs"
    caller.write_text("\n".join(["#![forbid(unsafe_code)]", "fn main() {", *calls, "}"]))
    binary = work / "readers"
    subprocess.run(["rustc", "--edition=2021", "-O", caller, "--extern", f"readers={library}", "-o", binary], check=True)
    subprocess.run([binary], check=True)
    print(f"{len(calls)} safe Rust reads matched")


def check(core,cc,work,source,rows):
    work = work / source.stem
    work.mkdir()
    encode = lambda data: ",".join(map(str,data)) or "-"
    record = work/"cases"
    record.write_text("".join(f"{name} {encode(data)} {mode} {v} {out if out is not None else '-'} {encode(after)}\n"
                              for name,data,mode,v,out,after in rows))
    subprocess.run(["lake","env","lean","--run",HERE/"Reference.lean",source,record],cwd=core,check=True)
    names = dict.fromkeys(row[0] for row in rows)
    entries = [arg for name in names for arg in (name, 'vive_probe_' + name)]
    subprocess.run([core/'.lake/build/bin/nativeC', 'export-many', source, work, *entries], check=True)
    lib = work/'probes.so'
    subprocess.run([cc, '-std=c11', '-O2', '-shared', '-fPIC', '-I', core/'runtime',
                    *sorted(work.glob('*.c')), '-o', lib], check=True)
    library = C.CDLL(str(lib))
    calls = 0
    for name, group in itertools.groupby(sorted(rows, key=lambda row: row[0]), key=lambda row: row[0]):
        fn = getattr(library, 'vive_probe_' + name)
        fn.argtypes = [C.c_void_p,C.c_size_t,C.c_uint64,C.c_uint64,C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
        for _,data,mode,v,out,after in group:
            for pad in (0,1,7):
                initial = b"\xA5"*pad + data + b"\xB7"*11
                storage = C.create_string_buffer(initial)
                result = C.c_uint64(SENTINEL)
                ok = fn(C.byref(storage,pad),len(data),mode,v,C.byref(result))
                assert (ok,result.value,storage.raw) == (out is not None,out if out is not None else SENTINEL,
                                                         initial[:pad]+after+initial[pad+len(data):]+b"\0"), (name, data, mode, v, out, ok, result.value)
                calls += 1
    print(f"{calls} native return, region and canary frames matched")

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--core",type=Path,default=CORE)
    ap.add_argument("--cc",default="cc")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for source,rows in (("fields.vive",cases()),("words.vive",word_cases()),("suffix.vive",suffix_cases())):
            check(args.core.resolve(),args.cc,Path(tmp),HERE/source,list(rows))
        core = args.core.resolve()
        fixture = core / "tests/integration/checked_optimizer"
        subprocess.run(["lake", "env", "lean", "--run", fixture / "Decisions.lean",
                        fixture / "accesses.vive"], cwd=core, check=True)
        check(core, args.cc, Path(tmp), fixture / "accesses.vive", [*mixed_accesses(), *borrowed_accesses()])
        rust_readers(core, Path(tmp), fixture / "accesses.vive")
