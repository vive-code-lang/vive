"""Compare the registered FFmpeg expression API, persistent state and callbacks."""
import argparse
from collections import Counter
from difflib import unified_diff
from pathlib import Path
from random import Random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def corpus():
    for literal in ("", " ", ".", "+", "foo", "0", "-0", ".75", "-3.25", "1e-100",
                    "0x12ab", "0x1p3", " 0x1p3", "nan", "-inf", "1e500"):
        for suffix in ("", "B", "dB", "dBB", "kiB", "Ki", "MiB", "GiB", "tail"):
            yield "n " + literal + suffix
    for prefix in "yzafpnumcdhkKMGTPEZY":
        for suffix in ("", "B", "i", "iB"):
            yield "n 2.75" + prefix + suffix + ".tail"
    exprs = [
        "", "1foo", "(", "()", "sin(", "sin(1", "sin(1,)", "if(0,2,)",
        "min(,2)", "sin(1,,3)", "sin(1,2,3,4)", "x()", "tap!ignored(4)",
        "st(0,ld(0)+1);again(ld(0));ld(0)", "pair(tap(1),tap(2))", "pair(pair(x,1),pair(x,2))", "tap(tap(x))",
        "PI+E+PHI+QP2LAMBDA", "$arg!", "_p(2)", "sin(0)", "pifoo", "0x10 * 2KiB",
        " ( 2 +3 ) * -4^2 ", "2^3^2", "2^-3^2", "-2^2", "-3dB^2", "-3dB+2",
        "st(2,x);ld(2)", "st(0,0);while(lt(ld(0),4),st(0,ld(0)+1))",
        "while(0,tap(1))", "if(1,tap(2),tap(3))", "ifnot(1,tap(1))",
        "between(tap(0),2,tap(3))", "clip(tap(0),0,10)", "clip(tap(0),3,2)",
        "sgn(tap(-1))", "print(tap(x),17)", "taylor(ld(4),0.5,4)",
        "st(0,17);root(ld(0)^2-2,10)+ld(0)", "root(NAN,2)",
        "random(1)", "randomi(1,-4,7)", "st(1,123);random(1);randomi(1,1,55)",
        "st(2,NAN);random(2)", "st(-1,9);ld(-5)", "st(15,13);ld(20)",
        "time(0)>0", "gt(time(0),1)", "-squish(0)", "-gauss(0)",
        "-lerp(1,3,.5)", "-print(2)", "if(x,tap(1),3);tap(5)",
    ]
    for x in ("0", "-0", ".25", "-1", "NAN", "INF"):
        for name in ("abs sin cos tan sinh cosh tanh asin acos atan exp log squish gauss "
                     "st floor ceil trunc round sqrt sgn isnan isinf not").split():
            exprs.append(f"{name}({x})")
    for x, y in (("0", "-0"), ("-12.75", "5"), ("1", "0"), ("NAN", "2"), ("2", "NAN")):
        for name in ("mod max min eq gt gte lt lte pow hypot gcd bitand bitor atan2").split():
            exprs.append(f"{name}({x},{y})")
    for depth in (98, 99, 100, 101):
        exprs += ["(" * depth + "3" + ")" * depth, "+".join(["3"] * (depth + 1))]
    yield from ("e " + expr for expr in exprs)
    yield from ("c " + expr for expr in ("", ";", ";;;", ";".join([""] * 50), "1+;", "sin(,)"))


def arithmetic_cases():
    # Whole expressions matter: cancellation in x - floor(x/y)*y and the
    # rounding of x + (y-x)*z depend on the native compiler's contraction.
    rng = Random(20261117)
    cases = {}
    for _ in range(256):
        a, b, c = (rng.uniform(-2, 2) * 2 ** rng.randint(-45, 45) for _ in range(3))
        for expr in (f"mod({a!r},{b!r})", f"lerp({a!r},{b!r},{c!r})", f"gauss({a!r})",
                     f"st(1,123);randomi(1,{a!r},{b!r})"):
            cases[expr] = None
    for a in ("NAN", "-NAN", "NAN(16)", "-0", "0", "INF", "-INF", "1", "-1"):
        for b in ("NAN", "-NAN", "-0", "0", "INF", "-INF", "3", "-3"):
            for expr in (f"gauss({a})", f"mod({a},{b})", f"clip({a},{b},2)"):
                cases[expr] = None
    yield from ("e " + expr for expr in cases)


def client(build, exe, source="check.c"):
    argv = client_link(build)
    argv[argv.index("-o") + 1] = exe
    argv[1:1] = ["-std=c17", "-I.", "-Isrc", str(HERE / source)]
    subprocess.run(argv, cwd=build, check=True)
    return exe


def compare_traces(stock, candidate, work, data=None, suffix=""):
    outputs = []
    for arm, exe in (("stock", stock), ("surface", candidate)):
        process = subprocess.run([exe], input=data, capture_output=True)
        (work / (arm + suffix + ".txt")).write_bytes(process.stdout)
        (work / (arm + suffix + ".stderr")).write_bytes(process.stderr)
        process.check_returncode()
        outputs.append(process.stdout.decode().splitlines())
    if outputs[0] != outputs[1]:
        diff = list(unified_diff(*outputs, fromfile="stock", tofile="surface"))
        (work / ("difference" + suffix + ".diff")).write_text("\n".join(diff) + "\n")
        raise ValueError("\n".join(diff[:30]))
    return len(outputs[0])


def compare(stock, candidate, work):
    cases = [*corpus(), *arithmetic_cases()]
    data = ("\n".join(cases) + "\n").encode()
    rows = compare_traces(stock, candidate, work, data)
    counts = Counter(s[0] for s in cases)
    print(f"Matched {counts['n']} numeric scans and {counts['e'] + counts['c']} expressions across {rows} public observations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    compare(client(args.stock.resolve(), work / "stock"), client(args.vive.resolve(), work / "vive"), work)
    controls = [client(build.resolve(), work / ("floating-" + name), "floating.c")
                for name, build in (("stock", args.stock), ("surface", args.vive))]
    rows = compare_traces(*controls, work, suffix="-floating")
    print(f"Matched {rows} numeric results, flags, callback modes and suffix scans.")
