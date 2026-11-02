"""Check real action outputs and compare admission without dereferencing synthetic addresses."""
import argparse
from itertools import product
from pathlib import Path
import ctypes as c
import json
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--built", type=Path, required=True)
parser.add_argument("--variants", type=Path, required=True)
args = parser.parse_args()
build = json.loads((args.built / "build.json").read_text())
prepared = Path(build["prepared"])
word = c.c_uint64
size = c.sizeof(word)
maximum = 2**(8*c.sizeof(c.c_void_p)) - 1
mask = 2**64 - 1

def limit(values):
    bounded, limit, offset, row, returned = values
    if bounded and returned >= limit:
        return 0
    return 1 if ((row+1) & mask) <= offset else 2

def cursor(values):
    populated, state, indexed, count = values
    if not populated:
        return int(not indexed)
    if state == 0:
        return 2 if count else 3
    if state == 1:
        return 3
    return None

values = (0,1,2,2**63,mask)
for key, required, oracle in [("defradb_limit",5,limit),("defradb_cursor",4,cursor)]:
    folder = args.variants.resolve() / "native" / key
    native = build["products"][key]
    stock = native["arms"]["after"]
    commands = json.loads((Path(native["driver"]).parent / "commands.json").read_text())
    compile_cmd = next(cmd for cmd in commands if cmd[-1] == stock["object"])
    link_cmd = next(cmd for cmd in commands if cmd[-1] == stock["library"])
    compiler_flags = compile_cmd[:compile_cmd.index("-c")]
    suffix = Path(stock["library"]).suffix
    names = ("original", "control-admission", "exact-frame")
    files = [prepared / "kernels" / key / "after.c", *(folder / (name+".c") for name in names[1:])]
    libraries = [Path(stock["library"]), *(folder / (name+suffix) for name in names[1:])]
    symbol = "vive_bench_" + key
    def load(path):
        handle = c.CDLL(str(path))
        func = getattr(handle, symbol)
        func.argtypes = (c.c_void_p, c.c_size_t, c.c_void_p)
        func.restype = c.c_bool
        return func
    funcs = list(map(load,libraries))
    calls = 0
    for fields in product(values, repeat=required):
        expected = oracle(fields)
        for n in (required,required+1):
            frame = (word*(required+1))(*fields,17)
            original = tuple(frame)
            for fn in funcs:
                action = word(mask)
                assert fn(frame,n,c.byref(action)) == (expected is not None), fields
                assert action.value == (mask if expected is None else expected), fields
                assert tuple(frame) == original
            calls += 1
    with tempfile.TemporaryDirectory(dir=folder) as scratch:
        address = []
        for name, source in zip(names,files):
            text = source.read_text()
            # Exercise precisely the wrapper's own admission, but return before
            # reading the frame or publishing a result. Numeric edge addresses
            # are therefore safe to use even when they cannot denote live objects.
            translation = text[:text.index("  vv_span x0 =")] + "  return true;\n}\n"
            src = Path(scratch)/(name+".c")
            src.write_text(translation)
            lib = Path(scratch)/(name+suffix)
            subprocess.run([*compiler_flags, link_cmd[1], str(src), "-o", str(lib)], check=True)
            address.append(load(lib))
        counts = list(range(0,required+4)) + [maximum//size - 1,maximum//size,maximum//size + 1,maximum]
        starts = sorted({*range(0,65),*range(maximum-65,maximum+1),4096,8192,2**63})
        boundaries = 0
        for n,start in product(counts,starts):
            extent = n*size
            ends = sorted(set(starts) | {p for base in (start,start+extent) for delta in range(-size-1,size+2)
                                         if 0 <= (p := base+delta) <= maximum})
            for out in ends:
                want = bool(start and out and start%c.alignment(word)==0 and n >= required and
                            extent <= maximum and start+extent-1 <= maximum and out+size-1 <= maximum and
                            (start+extent <= out or out+size <= start))
                for fn in address:
                    assert fn(start,n,out) == want, (key,start,n,out,want)
                boundaries += 1
    receipt = {"source":key,"arms":names,"live_policy_frames_per_arm":calls,
               "address_count_result_triples_per_arm":boundaries,"passed":True}
    print(json.dumps(receipt))
