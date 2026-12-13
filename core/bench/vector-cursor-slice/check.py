"""Check borrowed unread ranges, nested reads and owner settlement against Rust."""
import argparse
from functools import cache
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "view.vive"
MASK = 2**64 - 1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import check_owner_calls, native_rows


@cache
def normal(name, case):
    n, a, b, c = case
    v = list(range(n))
    h, events = 7, []

    def mix(x):
        nonlocal h
        h = (h * 33 + x) & MASK

    def take(x):
        mix(x)
        events.append(x)

    def scan(items):
        mix(len(items))
        for x in items:
            mix(x)

    if name == "drain_view":
        if not a <= b <= n:
            mix(0)
        else:
            unread = v[a:b]
            del v[a:b]
            mix(1)
            step = 0
            while True:
                scan(unread)
                if not unread:
                    break
                back = c if c < 2 else (c ^ step) & 1
                take(unread.pop(-1 if back else 0))
                step += 1
    elif name == "into_view":
        for _ in range(min(a, len(v))):
            take(v.pop(0))
        for _ in range(min(b, len(v))):
            take(v.pop())
        scan(v)
    else:
        if a > n:
            mix(0)
        else:
            mix(1)
            if a < len(v):
                take(v.pop(a))
                if a < len(v):
                    take(v.pop())
            unread = v[a:]
            fits = b + c <= len(unread)
            mix(int(fits))
            if fits:
                scan(unread[b:b+c])
                scan(unread[b:b+c])
    mix(len(v))
    for x in reversed(v):
        take(x)
    return h, events


def cases(name):
    for n in (0, 1, 2, 5, 9, 17):
        ix = sorted({0, 1, n//2, max(n-1, 0), n, n+1, MASK})
        if name == "drain_view":
            yield from ((n, a, b, c) for a, b, c in product(ix, ix, range(4)))
        elif name == "into_view":
            yield from ((n, a, b, 0) for a, b in product(ix, ix))
        else:
            for a in ix:
                rest = max(n-a-2, 0)
                cuts = sorted({0, 1, rest//2, rest, rest+1, MASK})
                yield from ((n, a, b, c) for b, c in product(cuts, cuts))


def trace(name, case, deny):
    allocated = 0 if name == "raw_view" and case[0] == 0 else case[0] + 1
    ok = not 0 <= deny < allocated
    h, events = normal(name, case) if ok else (0, range(deny - 2, -1, -1))
    return ok, h, allocated if ok else deny + 1, [(x + 1, 16, x) for x in events]


def negative(tmp):
    module = 'std.vector_into_iter (VectorDrain, vector_drain_next, vector_drain_slice)'
    examples = {
        "drop-drain-parent": ("pub proc bad(d:VectorDrain<word>, x?:word) ok = x err =\n"
            "  locals r:ref<VectorDrain<word>> s:slice<word>\n  ref.local r d\n"
            "  call vector_drain_slice<word> r s else refused\n  drop r\n"
            "  call vector_drain_next<word> d x -> yes no\nyes:\n  drop s\n  return ok\n"
            "no:\n  drop s\n  return err\nrefused:\n  drop r\n  return err", "'r' has a live read span or reference"),
        "drop-slice-parent": ("pub proc bad(c:compact<word>, x?:word) ok = x err =\n"
            "  locals s:slice<word> r:ref<word>\n  slice.open s c 0 1 else refused\n"
            "  slice.get r s 0 else miss\n  drop s\n  compact.next_back c x -> yes no\n"
            "yes:\n  drop r\n  return ok\nno:\n  drop r\n  return err\n"
            "miss:\n  drop s\nrefused:\n  return err", "'s' has a live read span or reference"),
        "drain-advance": ("pub proc bad(d:VectorDrain<word>, x?:word) ok = x err =\n"
            "  locals r:ref<VectorDrain<word>> s:slice<word>\n  ref.local r d\n"
            "  call vector_drain_slice<word> r s else refused\n"
            "  call vector_drain_next<word> d x -> yes no\nyes:\n  drop s\n  drop r\n  return ok\n"
            "no:\n  drop s\nrefused:\n  drop r\n  return err", "'d' has a live read span or reference"),
        "cursor-backed-element": ("pub proc bad(c:compact<word>, x?:word) ok = x err =\n"
            "  locals s:slice<word> r:ref<word>\n  slice.open s c 0 1 else refused\n"
            "  slice.get r s 0 else miss\n  compact.next_back c x -> yes no\n"
            "yes:\n  drop r\n  drop s\n  return ok\nno:\n  drop r\n"
            "miss:\n  drop s\nrefused:\n  return err", "'c' has a live read span or reference"),
        "wrong-parent": ("pub proc bad in a:ref<compact<word>> b:ref<compact<word>> s?:slice<word>@b "
            "ok = s err =\n  slice.open s a 0 0 else refused\n  return ok\nrefused:\n  return err", "must derive from"),
        "wrong-element": ("pub proc bad(c:compact<word>) ok = err =\n  locals s:slice<owner>\n"
            "  slice.open s c 0 1 else refused\n  drop s\n  return ok\nrefused:\n  return err", "expected"),
    }
    for name,(body,reason) in examples.items():
        f = tmp/(name+".vive")
        f.write_text("import "+module+"\n"+body+"\nend\n")
        res = sp.run([BIN/"vive","check",f], text=True, capture_output=True)
        assert res.returncode == 1 and reason in res.stderr, (name,res.stderr)
    return len(examples)


def check(tmp,sanitize):
    rust = tmp/"stock"
    sp.run([os.getenv("RUSTC","rustc"),"--edition=2021","-O",HERE/"stock.rs","-o",rust],check=True)
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    for name in ["drain_view","into_view","raw_view"]:
        data = list(cases(name))
        (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",SOURCE,name,"vive_shift"]))
        exe = tmp/name
        sp.run([os.getenv("CC","cc"),"-O2","-std=c11",*flags,"-I",tmp,"-I",CORE/"runtime",
                HERE/"audit.c","-o",exe],check=True)
        for case, row in zip(data, native_rows(rust, data, name), strict=True):
            h,events = normal(name,case)
            assert list(map(int,row.split())) == [h,*events], (name,case,row,h,events)
        trials = [(*c,d) for c in data for d in [-1,*range(c[0]+2)]]
        refs = check_owner_calls(CORE, SOURCE, name, exe, trials,
                                 lambda case, deny: trace(name, case, deny), fuel=1_500_000)
        summary, = native_rows(exe, trials, "--summary")
        nonempty, empty, invalid, original, null_empty, holes = map(int,summary.split())
        assert nonempty and empty and original and holes
        if name == "raw_view":
            assert invalid and null_empty
        else:
            assert invalid == null_empty == 0
        print(name,len(data),"stock,",len(trials),"allocation and settlement,",refs,"Reference;",
              nonempty,"nonempty,",empty,"empty,",invalid,"refused,",original,"original payload reads,",
              null_empty,"null-backed empty,",holes,"nonempty over holes",flush=True)
    print(negative(tmp),"checker refusals")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp),parser.parse_args().sanitize)
