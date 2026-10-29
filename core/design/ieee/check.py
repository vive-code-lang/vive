"""Compare exact Lean arithmetic with Berkeley SoftFloat and an admitted native process."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import random
import subprocess

HERE = Path(__file__).resolve().parent
SEED = 20261026


def corpus():
    rng = random.Random(SEED)
    rows = []
    pairs = {}
    for width, frac, exp, k in ((32,23,8,13),(64,52,11,27)):
        sign = 1 << (width-1)
        unit = 1 << frac
        inf = ((1 << exp)-1)*unit
        one = ((1 << (exp-1))-1)*unit
        edges = [0,1,2,3,unit-1,unit,unit+1,one-1,one,one+1,inf-1,inf,
                 inf+1,inf+unit//2,inf+unit//2+5]
        edges += [x|sign for x in edges]
        for x in edges:
            rows.extend((width,op,x,0,0) for op in ("bits","neg"))
            for y in edges:
                rows.extend((width,op,x,y,0) for op in ("add","sub","mul","div"))
                rows.append((width,"fma",x,y,rng.choice(edges)))
        for _ in range(1200):
            x,y,z = (rng.getrandbits(width) for _ in range(3))
            rows.extend((width,op,x,y,z) for op in ("bits","neg","add","sub","mul","div","fma"))
        for x in [0,1,2**24-1,2**24+1,2**24+3,2**53-1,2**53+1,2**53+3,2**64-1]:
            rows.append((width,"u64",x,0,0))
        for _ in range(1000):
            rows.append((width,"u64",rng.getrandbits(64),0,0))
            other = 96-width
            rows.append((width,f"from{other}",rng.getrandbits(other),0,0))
        # Exact product is 1-2^(-2k). Separate rounding makes it 1.
        x, y, z = one+(unit>>k), one-(unit>>(k-1)), one|sign
        pairs[width] = len(rows)
        rows.extend(((width,"fma",x,y,z), (width,"mul",x,y,0), (width,"add",one,z,0)))
    return rows, pairs


def nan(width, raw):
    frac, exp = (23,8) if width==32 else (52,11)
    mask = (1<<frac)-1
    return (raw>>frac)&((1<<exp)-1) == (1<<exp)-1 and bool(raw&mask)


def equivalent(row, reference, observed):
    width, op, *_ = row
    if op in ("bits","neg") or not nan(width,reference):
        return reference == observed
    return nan(width,observed) and bool(observed & (1<<(22 if width==32 else 51)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("lean","softfloat","work"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--cc",default="clang")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    lib = args.softfloat.resolve()
    lean = args.lean.resolve()
    core = HERE.parents[1]
    imports = os.pathsep.join((str(core/".lake/build/lib/lean"), str(work)))
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parents[1]), LEAN_PATH=imports)
    commands = []
    def run(argv, **kwargs):
        argv = list(map(str,argv))
        result = subprocess.run(argv, cwd=HERE, env=env, capture_output=True, **kwargs)
        commands.append({"argv":argv,"exit":result.returncode})
        return result
    def build(argv):
        result = run(argv)
        if result.returncode:
            raise RuntimeError(result.stderr.decode()+result.stdout.decode())
    build([lean.with_name("lake"),"-d",core,"build","Vive.IEEE"])
    build([lean,"-o",work/"Reference.olean","Reference.lean"])
    build([lean,"-o",work/"Proofs.olean","Proofs.lean"])
    build([args.cc,"-std=c11","-O2","-DUSE_SOFTFLOAT","-I",lib/"source/include","driver.c",
           lib/"build/Linux-x86_64-GCC/softfloat.a","-o",work/"soft-oracle"])
    build([args.cc,"-std=c11","-O2","-ffp-contract=off","-fno-fast-math","-frounding-math",
           "driver.c","-lm","-o",work/"native-probe"])
    rows, witnesses = corpus()
    data = "".join(" ".join(map(str,row))+"\n" for row in rows).encode()
    (work/"inputs.txt").write_bytes(data)
    outputs = {}
    for arm, argv in (("lean",[lean,"--run","Probe.lean"]), ("soft",[work/"soft-oracle"]),
                      ("native",[work/"native-probe"])):
        result = run(argv,input=data)
        (work/(arm+".stdout")).write_bytes(result.stdout)
        (work/(arm+".stderr")).write_bytes(result.stderr)
        assert result.returncode == 0, (arm,result.stderr[:1000])
        outputs[arm] = list(map(int,result.stdout.splitlines()))
        assert len(outputs[arm]) == len(rows), arm
    payloads = Counter()
    for i,row in enumerate(rows):
        expected = outputs["soft"][i]
        for arm in ("lean","native"):
            actual = outputs[arm][i]
            if not equivalent(row,expected,actual):
                raise AssertionError((i,row,arm,hex(expected),hex(actual)))
            if actual != expected:
                payloads[arm] += 1
    fused = {}
    for width,i in witnesses.items():
        precise, rounded, cancelled = outputs["lean"][i:i+3]
        assert precise != cancelled and cancelled == 0
        fused[width] = {"inputs":[hex(x) for x in rows[i][2:]], "fused":hex(precise),
                        "rounded_product":hex(rounded), "unfused":hex(cancelled)}
    controls = {}
    for invalid in ("upward","flush"):
        result = run([work/"native-probe",invalid],input=data[:0])
        assert result.returncode == 2 and not result.stdout and b"environment refused" in result.stderr
        controls[invalid] = result.stderr.decode().strip()
    result = {"seed":SEED,"rows":len(rows),"host":platform.machine(),
              "compiler":subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0],
              "lean":subprocess.check_output([lean,"--version"],text=True,env=env).strip(),
              "softfloat":subprocess.check_output(["git","-C",lib,"rev-parse","HEAD"],text=True).strip(),
              "operations":dict(Counter(f"{w}/{op}" for w,op,*_ in rows)),
              "quiet_nan_bit_differences_from_softfloat":dict(payloads),
              "fused_witnesses":fused, "native_environment":(work/"native.stderr").read_text().strip(),
              "refused_environments":controls}
    (work/"commands.json").write_text(json.dumps(commands,indent=2)+"\n")
    (work/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(rows)} cases agree at the specified bit/quiet-NaN boundary")


if __name__ == "__main__":
    main()
