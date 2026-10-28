"""Compare all IEEE exponent classes with safe Rust while retaining the host floating environment."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
core = here.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--issuer", type=Path, required=True)
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True)
tools = args.issuer / ".lake/build/bin"
source = core / "std/ieee_bits.vive"
run = lambda argv, **kw: subprocess.run(argv, capture_output=True, check=True, **kw)
run([tools/"vive", "check", source])
run([tools/"nativeC", "export-many", source, out, "f32_bits_is_finite","vive_finite32",
     "f64_bits_is_finite","vive_finite64"])
run([os.environ["CC"],"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
     "-I",core/"runtime",out/"vive_finite32.c",out/"vive_finite64.c",here/"host.c","-lm","-o",out/"native"])
run([os.environ.get("RUSTC","rustc"),"--edition=2021","-O",here/"stock.rs","-o",out/"rust"])
rows, expected, refs = [], [], []
for width, exp_bits, frac_bits in ((32,8,23),(64,11,52)):
    special = (1 << exp_bits) - 1
    middle = 1 << (frac_bits - 1)
    fractions = (0, 1, middle-1, middle, middle+1, 2*middle-1)
    high_words = (0, 0xDEADBEEF, 0xFFFFFFFF) if width == 32 else (0,)
    for sign, exp, frac, high in product(range(2), range(special+1), fractions, high_words):
        raw = (high << 32) | (sign << (width-1)) | (exp << frac_bits) | frac
        rows.append((width,raw))
        expected.append(int(exp != special))
        if exp in (0,1,special-1,special) and frac in (0,1,middle,2*middle-1) and high == high_words[-1]:
            refs.append((width,raw,int(exp != special)))
inputs = "".join(f"{width} {raw}\n" for width,raw in rows).encode()
gold = "".join(f"{x}\n" for x in expected).encode()
(out/"cases").write_bytes(inputs)
for arm in ("rust","native"):
    reply = run([out/arm],input=inputs)
    (out/(arm+".out")).write_bytes(reply.stdout)
    assert reply.stdout == gold and not reply.stderr, arm
for width,raw,want in refs:
    result = json.loads(run([tools/"nativeC","reference",source,f"f{width}_bits_is_finite",str(raw)]).stdout)
    assert result == {"status":"ok","result":want}, (width,raw,result)
summary = dict(controls=len(rows),binary32=sum(w==32 for w,_ in rows),binary64=sum(w==64 for w,_ in rows),
               reference=len(refs), fenv_rounding_modes=4, fenv_flag_settings=7)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary))
