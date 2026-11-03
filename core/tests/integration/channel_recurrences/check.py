"""Exercise lane-carried state, its scalar tail and a refusal after prior stores."""
import ctypes as C
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "rows.vive"


def main():
    histories = 0
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for root in ("rolling_row", "partial", "neighbour"):
            report = json.loads(subprocess.check_output([BIN / "vive", "loops", SOURCE, root, "--json"]))
            selected = any(row["kind"] == "channels" and row["disposition"] == "selected"
                           for p in report["profiles"] for row in p["plan"]["offers"])
            assert selected == (root == "rolling_row"), root
            source = out / (root + ".c")
            with source.open("w") as f:
                subprocess.run([BIN / "nativeC", "export", SOURCE, root, "vive_row"], stdout=f, check=True)
            library = out / (root + ".so")
            subprocess.run([os.environ.get("CC", "clang"), "-O3", "-std=c11", "-fPIC", "-shared",
                            "-I", CORE / "runtime", source, "-o", library], check=True)
            fn = C.CDLL(str(library)).vive_row
            fn.restype = C.c_bool
            fn.argtypes = [C.c_void_p,C.c_size_t,C.c_void_p,C.c_size_t,C.c_uint64,C.c_uint64,C.POINTER(C.c_uint64)]
            for lanes in (0,1,2,3,4,6,8,11,16,17):
                for size in (0,1,7,16,24,32,35,64,96):
                    for reject in (0,size//2,size):
                        rng = random.Random(71 + size)
                        data = bytearray(rng.randrange(255) for _ in range(size))
                        if reject < size:
                            data[reject] = 255
                        initial = rng.randbytes(size)
                        expected = bytearray(initial)
                        ok = lanes > 0 and (root != "neighbour" or lanes <= size)
                        if ok:
                            for lane in range(min(size,lanes)):
                                left = 0
                                for i in range(lane,size,lanes):
                                    if root == "partial" and data[i] == 255:
                                        ok = False
                                        break
                                    if root == "neighbour":
                                        left = (data[i] + expected[max(0,i-1)] + left) & 255
                                    else:
                                        left = ((data[i] ^ left) + expected[i]) & 255
                                    expected[i] = left
                                if not ok:
                                    break
                        actual = C.create_string_buffer(initial)
                        done = C.c_uint64(0xfeed)
                        observed = fn(bytes(data),size,actual,size,size,lanes,C.byref(done))
                        assert (observed,actual.raw[:size],done.value) == (ok,expected,size if ok else 0xfeed), (root,lanes,size,reject)
                        histories += 1
    print(f"{histories} interleaved, dependent and refusing frames matched")


if __name__ == "__main__":
    main()
