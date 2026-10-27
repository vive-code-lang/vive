"""Run checked scalar procedures against the frozen SoftFloat oracle and native C."""
import argparse
import ctypes as C
import json
from pathlib import Path
import random
import subprocess

from build_regions import HERE, build
from check import equivalent

SIGNAL = 0xABCD37028879ABCD
WORD = C.c_uint64


def atomic(w, op):
    ty = f"f{w}"
    kinds = {"bits": [ty], "neg": [ty], "u64": ["word"], "fma": [ty] * 3,
             "from32": ["f32"], "from64": ["f64"]}
    args = kinds.get(op, [ty] * 2)
    mnemonic = {"u64": "of_word", "from32": "convert", "from64": "convert"}.get(op, op)
    ret = "word" if op == "bits" else ty
    names = list("abc")[:len(args)]
    name = f"p{w}_{op}"
    header = " ".join(f"{n}:{t}" for n,t in zip(names,args))
    return name, len(args), (f"proc {name} in {header} out?:{ret} ok = out err =\n"
                             f"  fp.{mnemonic} out {' '.join(names)}\n  return ok\nend\n")


EXTRA = """proc checked_bits in w:word out?:word ok = out err =
  locals x:f32
  fp.from_bits x w ?
  fp.bits out x
  return ok
end
proc unused_import in w:word n:word out?:f64 ok = out err =
  locals x:f32
  fp.from_bits x w ?
  fp.of_word out n
  return ok
end
proc repeat_payload in a:f32 b:f32 out?:word ok = out err =
  locals x:f32 first:word other:word
  fp.add x a b
  fp.bits first x
  fp.bits other x
  eq first other ?
  sub out first other
  return ok
end
"""


def prepare(corpus, work, run):
    soft = list(map(int,(corpus/"soft.stdout").read_text().splitlines()))
    rows = (corpus/"inputs.txt").read_text().splitlines()
    programs, calls = {}, []
    for row, expected in zip(rows,soft,strict=True):
        w, op, *raw = row.split()
        name, count, source = atomic(int(w),op)
        programs[name] = source
        calls.append((name,tuple(map(int,raw[:count])),expected,int(w),op))
    fixtures = work/"atom.vive"
    fixtures.write_text("import storage\n"+"\n".join(programs.values())+EXTRA)
    sources = [fixtures,HERE/"consumers/resample.vive",HERE/"consumers/number.vive"]
    # Use independent SoftFloat at every rounding point of each library expression.
    stage_id = 0
    def stage(width, op, *columns):
        nonlocal stage_id
        stage_id += 1
        data = "".join(" ".join(map(str,(width,op,*values,*([0]*(3-len(values))))))+"\n"
                       for values in zip(*columns,strict=True)).encode()
        return list(map(int,run(f"soft-stage-{stage_id}",[corpus/"soft-oracle"],data).splitlines()))
    rng = random.Random(0x771750)
    n = 256
    samples = [[rng.getrandbits(32) for _ in range(n)] for _ in range(4)]
    for i,x in enumerate((0x4b800000,0x3f800000,0xcb800000,0x3f800000)):
        samples[i][0] = x
    left = stage(32,"add",*samples[:2]); right = stage(32,"add",*samples[2:])
    for args, out in zip(zip(*samples),stage(32,"add",left,right),strict=True):
        calls.append(("swr_neon_sum4",args,out,32,"add"))
    x,y = samples[:2]
    den = [rng.getrandbits(64) or 1 for _ in range(n)]
    frac = [rng.randrange(d) for d in den]
    delta = stage(64,"from32",stage(32,"sub",y,x))
    base = stage(64,"from32",x)
    reciprocal = stage(64,"div",[0x3ff0000000000000]*n,stage(64,"u64",den))
    weighted = stage(64,"mul",delta,reciprocal)
    result = stage(32,"from64",stage(64,"fma",weighted,stage(64,"u64",frac),base))
    for args, out in zip(zip(x,y,frac,den),result,strict=True):
        calls.append(("swr_linear_f32_arm",args,out,32,"fma"))
    for name, args in [("checked_bits",[1<<32]),("checked_bits",[(1<<64)-1]),
                       ("unused_import",[1<<32,1]),("swr_neon_sum4",[1,2,3,1<<32]),
                       ("swr_linear_f32_arm",[0,0,0,0]),("swr_linear_f32_arm",[1,2,4,3]),
                       ("p32_add",[1<<32,0])]:
        calls.append((name,args,None,32,"bits"))
    for word in [0,1,0x80000000,0x7f812345,0xffffffff]:
        calls.append(("checked_bits",[word],word,32,"bits"))
    calls.append(("unused_import",[0,1],0x3ff0000000000000,64,"bits"))
    calls.append(("repeat_payload",[0x7f812345,0],0,32,"bits"))
    # The Number variants have a separate Rust oracle. These smoke inputs also
    # exercise the independent author's exact imported source through both backends.
    examples = [("number_positive",2**53+1,0x4340000000000000),
                ("number_negative",2**63,0xc3e0000000000000),
                ("number_float",2**63,2**63)]
    calls.extend((name,[word],out,64,"bits") for name,word,out in examples)

    return sources, calls, len(rows), 2 * n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("lean","core-lib","corpus","work"):
        parser.add_argument("--"+name, type=Path, required=True)
    args = parser.parse_args()
    lean, core, corpus, work = (p.resolve() for p in (args.lean,args.core_lib,args.corpus,args.work))
    env = build(lean, core, work)
    receipts = []
    def run(label, argv, data=None, status=0):
        argv = list(map(str,argv))
        result = subprocess.run(argv,cwd=HERE,env=env,input=data,capture_output=True)
        (work/(label+".stdout")).write_bytes(result.stdout)
        (work/(label+".stderr")).write_bytes(result.stderr)
        receipts.append({"label":label,"argv":argv,"status":result.returncode})
        if result.returncode != status:
            raise RuntimeError((label,result.returncode,result.stdout[-1200:],result.stderr[-1200:]))
        return result.stdout

    sources, calls, atomic_count, media_count = prepare(corpus,work,run)
    region = [lean,"--run","Region.lean"]
    names = run("check",[*region,"check",*sources]).decode().splitlines()
    (work/"regions.c").write_bytes(run("emit",[*region,"emit",*sources]))

    request = "".join(name+" "+" ".join(map(str,argv))+"\n" for name,argv,*_ in calls).encode()
    (work/"region-inputs.txt").write_bytes(request)
    actual = run("reference",[*region,"run",*sources],request).decode().splitlines()
    def compare(arm, output):
        diffs = 0
        for case, value in zip(calls,output,strict=True):
            name, argv, expected, width, op = case
            if expected is None:
                assert value == "refused", (arm,name,argv,value)
            else:
                assert value != "refused" and equivalent((width,op),expected,int(value)), (arm,case,value)
                diffs += int(value) != expected
        return diffs
    differences = {"reference":compare("reference",actual)}
    for cc in ("clang","gcc"):
        shared = work/(cc+".so")
        flags = ["-std=c11","-O2","-frounding-math","-ffp-contract=off","-fno-fast-math"]
        run(cc+"-build",[cc,*flags,"-shared","-fPIC","-I",HERE,work/"regions.c","-lm","-o",shared])
        lib = C.CDLL(str(shared))
        entries, output = {}, []
        for name,argv,*_ in calls:
            if name not in entries:
                f = getattr(lib,f"vive_scalar_{names.index(name)}")
                f.argtypes = [WORD]*len(argv)+[C.POINTER(WORD)]
                f.restype = C.c_int
                entries[name] = f
            out = WORD(SIGNAL)
            ok = entries[name](*argv,C.byref(out))
            assert ok in (0,1) and (ok or out.value == SIGNAL), (cc,name,argv,ok,out.value)
            output.append(str(out.value) if ok else "refused")
        (work/(cc+"-native.stdout")).write_text("\n".join(output)+"\n")
        differences[cc] = compare(cc,output)
        guard = work/"guard.c"
        guard.write_text('#define main driver_main\n#include "driver.c"\n#undef main\n'
                         f'extern int vive_scalar_{names.index("checked_bits")}(uint64_t,uint64_t*);\n'
                         'int main(int argc,char **argv) { uint64_t out=19; if(argc!=2)return 1;\n'
                         'force_control(argv[1]);\n'
                         f'return vive_scalar_{names.index("checked_bits")}(1,&out) || out!=19; }}\n')
        run(cc+"-guard-build",[cc,*flags,"-I",HERE,guard,work/"regions.c","-lm","-o",work/(cc+"-guard")])
        for mode in ("upward","flush"):
            run(cc+"-refuse-"+mode,[work/(cc+"-guard"),mode])

    bad = [
        ("x:f32 y:f64","f32","fp.add out x y","expected"),
        ("x:word y:f32","f32","fp.mul out x y","expected"),
        ("x:f32","f32","fp.convert out x","different precisions"),
        ("x:word","f32","fp.from_bits out x","refusal edge"),
        ("x:word","f64","fp.from_bits out x ?","refusal edge"),
        ("x:f32","f64","fp.of_word out x","expected"),
        ("x:f32","f32","fp.add out x missing","unavailable"),
        ("x:f32 y:f64","f64","fp.convert y x\n  fp.neg out y","already live")]
    for i,(inputs,ret,ops,fragment) in enumerate(bad):
        file = work/f"bad-{i}.vive"
        file.write_text(f"proc bad in {inputs} out?:{ret} ok = out err =\n  {ops}\n  return ok\nend\n")
        run(f"bad-{i}",[*region,"check",file],status=1)
        assert fragment in (work/f"bad-{i}.stderr").read_text(), (i,fragment)
    result = {"procedures":len(names),"atomic_cases":atomic_count,"media_compositions":media_count,
              "total_per_backend":len(calls),"refusals":sum(c[2] is None for c in calls),
              "quiet_nan_bit_differences_from_softfloat":differences,"negative_sources":len(bad),
              "incompatible_environment_controls_per_native_compiler":2}
    (work/"commands.json").write_text(json.dumps(receipts,indent=2)+"\n")
    (work/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
