import csv
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from importlib import import_module

root = Path("/tmp/xatu-slot-run")
baseline = Path("/tmp/xatu-map-iteration-release/core")
candidate = root / "core"
sys.path.insert(0, str(baseline))
oracle = {kind: import_module("bench." + bench + ".measure").digest for kind, bench in [
    ("wrap_words","deque-gap"), ("wrap_owners","deque-gap"),
    ("iter_words","map-iteration"), ("iter_owners","map-iteration")]}
previous = {"wrap": Path("/tmp/xatu-shorter-release/timing"),
            "iter": Path("/tmp/xatu-map-iteration-release/timing")}
def run(record, command, *, audit=False):
    cmd = list(map(str, command))
    started = time.time_ns()
    child = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    stdout, stderr = child.communicate()
    print(json.dumps(dict(argv=cmd, pid=child.pid, start_ns=started, end_ns=time.time_ns(),
                          status=child.returncode, stdout=stdout, stderr=stderr)), file=record, flush=True)
    if child.returncode or (stderr and not audit):
        raise RuntimeError((cmd, child.returncode, stderr))
    return (stdout.split(), stderr.split()) if audit else stdout

def main():
    (root / "products").mkdir(exist_ok=True)
    record = (root / "screen-build.jsonl").open("x")
    checks = 0
    audits = 0
    for kind, digest in oracle.items():
        group = kind.split("_")[0]
        bench = "deque-gap" if group == "wrap" else "map-iteration"
        clock = previous[group] / kind
        dest = root / "products" / kind
        dest.mkdir()
        arms = ["checked", "run"]
        if group == "wrap": arms.append("target")
        for arm in arms:
            core = candidate if arm == "run" else baseline
            source = core / "bench" / bench / f"{kind}.vive"
            text = run(record,[core/".lake/build/bin/nativeC","export",source,f"{kind}_run",f"vive_{kind}"])
            if arm == "checked":
                assert text == (clock / f"{kind}.c").read_text(), kind
            if arm == "target":
                before = "vv_slots_vacant(&(*a0), s6)"
                assert text.count(before)==1
                assert "vv_slots_has(&(*a0), s4) && " + before in text
                text = text.replace(before,"(s6 < (*a0).cap)")
            if arm == "run":
                control=(dest / "checked.c").read_text()
                assert text == control.replace("if (p->used[i])","if (vv_slots_has(p, i))"),kind
            unit = dest / f"{arm}.c"
            unit.write_text(text)
            obj = dest / f"{arm}.o"
            run(record,["/usr/bin/clang","-O3","-march=x86-64-v3","-std=c11","-DVIVE_OBSERVE=0",
                        "-I",core/"runtime","-c",unit,"-o",obj])
            for auditing in ("","-audit"):
                extra = [clock/"audit.o"] if auditing else []
                run(record,["/usr/bin/clang",clock/f"{kind}-vive{auditing}-clock.o",*extra,obj,
                            "-pthread","-lm","-ldl","-o",dest/f"{arm}{auditing}"])
            for n, mode in itertools.product((0,1,2,3,7,8,16,32,4096,65536),range(4)):
                h = digest(kind,n,mode)
                out = run(record,[dest / arm,n,mode,1])
                assert int(out.split()[0]) == h
                checks += 1
                if n in (4096,65536):
                    actual, ac=run(record,[dest/f"{arm}-audit",n,mode,1], audit=True)
                    original, oc=run(record,[clock/f"{kind}-vive-audit",n,mode,1], audit=True)
                    assert actual[0] == original[0] == str(h) and len(ac) == 6 and ac == oc, (kind,arm,n,mode,actual,original)
                    audits += 1
        (dest / "rust").symlink_to(clock / f"{kind}-rust")
        print(kind, "passed", flush=True)
    print(f"{checks} native checks, {audits} full allocator-component comparisons")
if __name__=="__main__": main()
