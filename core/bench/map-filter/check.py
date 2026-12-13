"""Compare retained/extracted map entries with safe Rust, original allocations and lookup chains."""
from itertools import product
from pathlib import Path
import gzip
import json
import os
import re
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent

CORE = HERE.parents[1]
out, issuer = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
worker = CORE / "bench/slice-match/query-only/Worker.lean"
cc, rust = os.environ.get("CC", "clang-18"), os.environ.get("RUSTC", "rustc")


def run(*argv, data=None):
    p = sp.run(argv, text=True, capture_output=True, input=data)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stderr[-3000:]))
    return p.stdout


def tape(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def observed(unit, src):
    names = ("map_filter", "map_filter_next", "map_filter_key", "map_filter_keep", "map_filter_take", "map_filter_close")
    workers = run("lake", "-d", issuer, "env", "lean", "--run", worker, src, "map_filter_trace", *names)
    symbols = dict(zip(names, workers.splitlines(), strict=True))
    def body(name):
        return re.search(r"^(?:static inline )?(?:bool|int) " + symbols[name] + r"\([^\n]+\) \{\n.*?^\}", unit, re.M | re.S)[0]
    map_type, scan_type = re.findall(r"(vv_type_\d+) \*restrict a\d", body("map_filter").splitlines()[0])
    visit_type = re.findall(r"(vv_type_\d+) \*restrict a\d", body("map_filter_next").splitlines()[0])[1]
    bucket_type = re.search(r"\(\((vv_type_\d+) \*\)s\d+\.data\)\[", body("map_filter_next"))[1]
    header = f"typedef {map_type} Map;\ntypedef {scan_type} Scan;\ntypedef {visit_type} Visit;\ntypedef {bucket_type} Bucket;\n#include \"observe.inc\"\n"
    # Put the hooks after the type definitions, outside conditional worker attributes.
    end = max(m.end() for m in re.finditer(r"^} vv_type_\d+;\n", unit, re.M))
    unit = unit[:end] + header + unit[end:]
    hooks = ("filter_opened(a0);", "filter_next(a1,a2);", "filter_borrow(a0,*a1);",
             "filter_kept(a1,a2);", "filter_took(a1,a2);", "filter_closed(a1);")
    for name, hook in zip(names, hooks, strict=True):
        original = body(name)
        marker = ") {\n" if name == "map_filter" else "return true;"
        assert original.count(marker) == 1
        replacement = marker + hook + "\n" if name == "map_filter" else hook + " " + marker
        unit = unit.replace(original, original.replace(marker, replacement))
    return unit, symbols


def chosen(i, predicate):
    return predicate == 1 or predicate == 2 and not i % 2 or predicate >= 3 and i == predicate - 3


def parse(line):
    marks, trace = line.split("|")
    ok, result, attempts, *events = trace.split()
    return list(map(int, marks.split())), (int(ok), int(result), int(attempts)), [tuple(map(int, x.split(","))) for x in events]


def check_normal(c, gold, actual, audit):
    _, n, _, pred, limit, change = c
    all_keys = (1 << n) - 1
    eligible = sum(1 << i for i in range(n) if chosen(i, pred))
    (seen, removed, changed, remaining, interrupted) = actual
    rust_seen, rust_removed, rust_changed, rust_remaining, *retain = gold
    marks, status, events = audit
    assert status[0:2] == (1, remaining) and marks[0] == 1 and not interrupted
    assert (seen, removed, changed) == tuple(marks[-3:])
    assert seen.bit_count() == marks[3] == marks[4] and removed.bit_count() == marks[5]
    assert remaining == all_keys ^ removed and rust_remaining == all_keys ^ rust_removed
    assert changed == (seen if change else 0) and rust_changed == (rust_seen if change else 0)
    assert not ((removed | rust_removed) & ~eligible) and not (removed & ~seen or rust_removed & ~rust_seen)
    assert removed.bit_count() == rust_removed.bit_count() == min(limit, eligible.bit_count())
    assert retain == [all_keys, eligible, all_keys if change else 0, all_keys ^ eligible]
    if limit >= eligible.bit_count():
        assert removed == rust_removed == eligible
    if limit > eligible.bit_count():
        assert seen == rust_seen == all_keys
    if limit == 0:
        assert seen == rust_seen == 0
    return len(events)


cases = {(cap, n, salt, pred, limit, change) for n in (0, 1, 3, 8, 17, 31)
         for cap, salt, pred, limit, change in product({n, 64}, (0, 11), (0, 1, 2, 3+n//2), {0, 1, 3, n+1}, range(3))}
cases.update((6, 6, salt, pred, limit, 1) for salt, pred, limit in product(range(64), (1, 2, 3, 7), (1, 7)))
cases = sorted(cases)
(out / "cases.tsv").write_text(tape(cases))
version = run(rust, "--version").strip()
assert version.startswith("rustc 1.88.0 ")
run(rust, "--edition=2021", "-O", HERE / "stock.rs", "-o", out / "stock")
qualification = {}
for idx, kind in enumerate(("word", "owner")):
    d = out / kind
    d.mkdir()
    src = HERE / f"{kind}.vive"
    (d / "check.stdout").write_text(run(bins / "vive", "check", src))
    unit = run(bins / "nativeC", "export", src, "map_filter_trace", "vive_map_filter")
    (d / "unit.c").write_text(unit)
    instrumented, symbols = observed(unit, src)
    (d / "observed.c").write_text(instrumented)
    (d / "symbols.json").write_text(json.dumps(symbols, indent=2)+"\n")
    flags = ["-std=c11", "-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-I", issuer / "runtime", "-I", d, "-I", HERE]
    for label in ("pristine", "audit"):
        options = ["-DAUDIT"] if label == "audit" else []
        if kind == "owner": options.append("-DOWNED")
        run(cc, *flags, *options, HERE / "host.c", "-o", d / label)
    gold = run(out / "stock", data=tape([(idx,*c) for c in cases])).splitlines()
    (d / "rust.tsv").write_text("\n".join(gold)+"\n")
    pristine = run(d / "pristine", data=tape([(*c,r,-1) for c in cases for r in range(5)])).splitlines()
    (d / "pristine.tsv").write_text("\n".join(pristine)+"\n")
    normal = run(d / "audit", data=tape([(*c,3,-1) for c in cases])).splitlines()
    refusals = [(0,6,salt,pred,limit,change) for salt,pred,limit,change in product((3,11),(0,1,2),(1,7),(0,2))]
    refusals += [(17,17,37,2,18,2),(0,17,63,1,6,2)]
    preview = run(d/"audit", data=tape([(*c,3,-1) for c in refusals])).splitlines()
    trials = [(c, deny) for c, sample in zip(refusals, preview, strict=True) for deny in range(parse(sample)[1][2]+1)]
    raw = run(d/"audit", data=tape([(*c,3,deny) for c,deny in trials])).splitlines()
    with gzip.open(d/"observed.tsv.gz", "wt", compresslevel=2) as f:
        for c,line in zip(cases,normal,strict=True): print(*c,3,-1,line,file=f)
        for (c,deny),line in zip(trials,raw,strict=True): print(*c,3,deny,line,file=f)
    counts = dict(rust_extract=len(cases),rust_retain=len(cases),native_reports=len(pristine),normal_histories=len(normal),
                  denial_trials=len(raw),setup_refusals=0,replacement_refusals=0,releases=0,borrowed_keys=0,
                  backshifts=0,wrap_backshifts=0,same_position_visits=0,initial_wrapped_entries=0,reference=0)
    refs=[]
    for i,(c,oracle,line) in enumerate(zip(cases,gold,normal,strict=True)):
        rows=[v.split() for v in pristine[i*5:i*5+5]]
        assert all(row[0]=="1" for row in rows)
        actual=[int(row[1]) for row in rows]
        record=parse(line);counts["releases"]+=check_normal(c,list(map(int,oracle.split())),actual,record)
        m=record[0]
        for key,index in (("borrowed_keys",4),("backshifts",7),("wrap_backshifts",8),("same_position_visits",9),("initial_wrapped_entries",10)):
            counts[key]+=m[index]
        if i%161==0:refs.append((c,3,-1,(1,actual[3])))
    for i,((c,deny),line) in enumerate(zip(trials,raw,strict=True)):
        marks,(ok,result,attempts),events=parse(line);n=c[1];counts["releases"]+=len(events)
        if not ok:
            assert marks[0]==0 and attempts==deny+1 and result==0
            counts["setup_refusals"]+=1
        else:
            assert marks[0]==1 and result==(((1<<n)-1)^marks[-2])
            if marks[6]:
                assert kind=="owner" and c[5]==2 and attempts==deny+1 and marks[-1].bit_count()==marks[3]-1
                counts["replacement_refusals"]+=1
        if i%73==0 or marks[6] and i%17==0:refs.append((c,3,deny,(ok,result)))
    for c,report,denied,expected in refs:
        flags=["--deny-allocation",str(denied)] if denied>=0 else []
        row=json.loads(run(bins/"nativeC","reference",src,"map_filter_trace",*map(str,(*c,report)),*flags,"--fuel","7000000"))
        ok,result=expected
        assert row==dict(status="ok" if ok else "err",result=result if ok else None),(c,denied,row,expected)
    counts["reference"]=len(refs);(d/"reference.json").write_text(json.dumps(refs)+"\n")
    assert counts["wrap_backshifts"] and counts["same_position_visits"]
    if kind=="owner":assert counts["replacement_refusals"]
    qualification[kind]=counts;print(kind,counts,flush=True)
(out/"qualification.json").write_text(json.dumps(dict(source=run("git","-C",CORE,"rev-parse","HEAD").strip(),
    issuer=run("git","-C",issuer,"rev-parse","HEAD").strip(),rust=version,roots=qualification),indent=2)+"\n")
