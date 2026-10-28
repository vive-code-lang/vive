"""Compare each adjacent predicate call, returned range, size hint and sorted result with Rust 1.88."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SRC = HERE / "trace.vive"


def events(n, mode, schedule):
    output = []
    calls = 0
    def adjacent(left, right):
        nonlocal calls
        a, b = (left >> 1) & 3, (right >> 1) & 3
        yes = (True, False, a == b, a <= b, (calls + left + 3*right) & 3 != 0)[mode]
        calls += 1
        output.append((1 << 60) | left << 17 | right << 1 | int(yes))
        return yes
    if schedule == 4:
        sorted_range = all(adjacent(i, i+1) for i in range(n-1))
        output.append((4 << 60) | sorted_range)
        return output
    first, end, turn = 0, n, 0
    while True:
        output.append((3 << 60) | int(first < end) << 16 | (end-first))
        if first == end:
            return output
        back = (schedule & 1) ^ ((schedule >> 1) & turn & 1)
        if back:
            cut = end-1
            while first < cut and adjacent(cut-1, cut):
                cut -= 1
            start, stop, end = cut, end, cut
        else:
            cut = first+1
            while cut < end and adjacent(cut-1, cut):
                cut += 1
            start, stop, first = first, cut, cut
        output.append((2 << 60) | start << 16 | stop)
        turn += 1


def check_rejections(out):
    lib = os.path.relpath(CORE / "std/slice_chunk_by.vive", out)
    cases = {
        "crossed": ("different view", """proc bad in a:slice<word> b:slice<word> p:GroupProbe<word>@a yes:word ok = err =
  locals s:GroupScan<word>@b
  call slice_chunk_by_answer<word> b p yes s -> fail fail
fail:
  fault"""),
        "forged": ("private to its module", """proc bad in a:slice<word> lo:word hi:word cut:word back:word p?:GroupProbe<word>@a ok a p err =
  pack p lo hi cut back
  return ok"""),
        "unfinished": ("expected GroupScan", """proc bad in a:slice<word> p:GroupProbe<word>@a ok = err =
  locals it:ChunkGroups<word>@a part:slice<word>@a
  call slice_chunk_by_finish<word> a p it part -> fail fail
fail:
  fault"""),
    }
    for name, (message, body) in cases.items():
        source = out / (name + ".vive")
        source.write_text(f"import {lib}\n{body}\nend\n")
        result = sp.run([BIN/"vive", "check", source], capture_output=True, text=True)
        assert result.returncode == 1 and message in result.stderr, result.stderr
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    out = parser.parse_args().out.resolve()
    out.mkdir(parents=True)
    run = lambda args, **kw: sp.run(args, check=True, capture_output=True, **kw)
    run([BIN/"vive","check",SRC])
    negatives = check_rejections(out)
    (out/"unit.c").write_bytes(run([BIN/"nativeC","export",SRC,"group_trace","vive_group_trace"]).stdout)
    cc = os.environ.get("CC","cc")
    run([cc,"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
         "-I",CORE/"runtime",out/"unit.c",HERE/"host.c","-o",out/"native"])
    run([os.environ.get("RUSTC","rustc"),"-O","-Funsafe-code",HERE/"stock.rs","-o",out/"stock"])
    trials, gold, refs = [], [], []
    for n, mode, schedule in product((*range(13),17,33,65), range(5), range(5)):
        stream = events(n,mode,schedule)
        for ordinal, token in enumerate([*stream,0]):
            trial = n,mode,schedule,ordinal
            trials.append(trial); gold.append(token)
            if n in (0,1,8) and mode in (2,4) and ordinal in (0,2,len(stream)-1):
                refs.append((trial,token))
    corpus = "".join(" ".join(map(str,t))+"\n" for t in trials)
    (out/"inputs").write_text(corpus)
    for binary in ("native","stock"):
        results = list(map(int,run([out/binary],text=True,input=corpus).stdout.splitlines()))
        for case, got, wanted in zip(trials,results,gold,strict=True):
            assert got == wanted, (binary,case,got,wanted)
    for trial, token in refs:
        result = json.loads(run([BIN/"nativeC","reference",SRC,"group_trace",*map(str,trial),"--fuel","300000"]).stdout)
        assert result == {"status":"ok","result":token}, (trial,result)
    print(len(trials),"Rust/native event ordinals,",len(refs),"Reference,",negatives,"rejected clients")


if __name__ == "__main__":
    main()
