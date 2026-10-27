"""Check full memory effects for grouped word results at a borrowed native entry."""
import argparse
import ctypes as C
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WORD = C.c_uint64
MASK = 2**64 - 1


def check(core, cc, work):
    words = (WORD * 48)()
    base = C.addressof(words)
    cases = 0
    for name, count in (("publish", 4), ("span_values", 3)):
        source = work / (name + ".c")
        with source.open("w") as out:
            subprocess.run([core / ".lake/build/bin/nativeC", "export", HERE / "publish.vive",
                            name, "vive_probe"], stdout=out, check=True)
        lib = work / (name + ".so")
        subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", core / "runtime",
                        source, "-o", lib], check=True)
        fn = C.CDLL(str(lib)).vive_probe
        fn.argtypes = [C.c_void_p, C.c_size_t, WORD] + [C.c_void_p] * count
        fn.restype = C.c_bool

        def invoke(out, data=base, size=2, take=1, invalid=False):
            nonlocal cases
            C.memset(base, 0xA5, C.sizeof(words))
            words[0] = 0x1200
            expected = bytearray(words)
            result = None
            if not invalid:
                if name == "publish":
                    if size:
                        expected[0] = 93
                    if size >= 2 and take:
                        result = expected[1]
                elif not take or size:
                    result = words[0] if take else 0
            if result is not None:
                for i, address in enumerate(out):
                    start = address - base
                    expected[start:start+8] = bytes(WORD(result + i))
            ok = fn(data, size, take, *out)
            assert (ok, bytes(words)) == (result is not None, expected), (name, out, size, take)
            cases += 1

        for slots in ([8,9,10,11], [11,10,9,8], [7,16,9,22], [8,9,21,22]):
            out = [base + i*8 for i in slots[:count]]
            for size in (0, 1, 2):
                for take in (0, 1):
                    invoke(out, size=size, take=take)
            for i in range(count):
                for value in (out[(i+1)%count], out[(i+1)%count]+1, base, base-3, 0, MASK-3):
                    other = out.copy()
                    other[i] = value
                    invoke(other, invalid=True)
                invoke(out, data=out[i], invalid=True)
            invoke(out, data=None, size=0, take=0)
            invoke(out, data=MASK-3, size=8, invalid=True)
            if name == "span_values":
                invoke(out, data=base+1, invalid=True)
                invoke(out, size=MASK, invalid=True)
        for first, step in [(MASK-7,8),(8,-8),(MASK-4,8)]:
            invoke([(first+i*step)&MASK for i in range(count)], take=0, invalid=True)
    print(f"{cases} complete return, memory and alias frames matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.core.resolve(), args.cc, Path(tmp))
