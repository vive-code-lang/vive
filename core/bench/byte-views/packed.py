"""Compare all packed reads with Python's byte decoding on exact, unaligned allocations."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
LAYOUTS = [(1, "little", "u8")] + [
    (size, order, f"u{size * 8}{suffix}")
    for size in (2, 3, 4, 6, 8) for order, suffix in (("little", "le"), ("big", "be"))
]
DATA = bytes.fromhex("81f405ea346bc91e0082bf7a")
MAX = (1 << 64) - 1
PROCEDURE = """proc {name} in src:{view} offset:word hit?:word out?:word ok = hit out err =
  bytes.read offset src offset {layout} -> found short
found:
  set hit 1
  jump done
short:
  set hit 0
done:
  set out offset
  return ok
end
"""
HOST = """#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
%s
int main(void) {
    const uint8_t seed[] = {%s};
    uint64_t hit, out;
    #define CASE(fn,n,offset,h,v) do { \\
        uint8_t *storage = n ? malloc(n + 1) : NULL; \\
        uint8_t *src = n ? storage + 1 : NULL; \\
        if (n) memcpy(src, seed, n); \\
        assert(fn(src,n,offset,&hit,&out) && hit == h && out == v); \\
        assert(!n || !memcmp(src, seed, n)); \\
        free(storage); \\
    } while (0)
%s
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "read.vive"
        program = ["import storage\n"]
        decls, expressions, cases, exports = [], [], [], []
        for width, order, layout in LAYOUTS:
            for view, qualifier, suffix in (("bytes", "const ", "ro"), ("mutbytes", "", "rw")):
                name = f"read_{layout}_{suffix}"
                program.append(PROCEDURE.format(name=name, view=view, layout=layout))
                exports.append(name)
                decls.append(f"bool vive_{name}({qualifier}uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);")
                for size, offset in [(width, 0), (width+1, 1), (len(DATA), 2),
                                     (width-1, 0), (width, 1), (width, width),
                                     (0, 0), (len(DATA), MAX), (len(DATA), MAX-width+1)]:
                    data = DATA[:size]
                    hit = int(offset + width <= size)
                    value = int.from_bytes(data[offset:offset+width], order) if hit else offset
                    octets = ",".join(map(str, data)) or "-"
                    cases.append(f"{name} {octets} {offset} {hit} {value}")
                    expressions.append(f"    CASE(vive_{name},{size},UINT64_C({offset}),{hit},UINT64_C({value}));")
        src.write_text("\n".join(program))
        corpus = work / "cases"
        corpus.write_text("\n".join(cases))
        subprocess.run(["lake", "env", "lean", "--run", HERE/"Packed.lean", src, corpus], cwd=CORE, check=True)
        emitted = []
        for name in exports:
            unit = work / f"{name}.c"
            with unit.open("w") as output:
                subprocess.run([args.bin_dir/"nativeC", "export", src, name, "vive_"+name], stdout=output, check=True)
            emitted.append(unit)
        host = work / "host.c"
        host.write_text(HOST % ("\n".join(decls), ",".join(map(str, DATA)), "\n".join(expressions)))
        san = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        for mode in ([], ["-U__BYTE_ORDER__"]):
            exe = work / "read"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *san, *mode,
                            "-I", CORE/"runtime", host, *emitted, "-o", exe], check=True)
            subprocess.run([exe], check=True)
        print(f"packed reads: {len(cases)} cases passed reference, native and forced portable byte order")


if __name__ == "__main__":
    main()
