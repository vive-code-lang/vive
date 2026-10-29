"""Link the measured join workers into two clock layouts and verify each complete result."""
import csv
import json
from pathlib import Path
import subprocess
import sys

previous, selected, out = map(Path, sys.argv[1:])
out.mkdir()
cxx = "/usr/bin/clang++-18"
flags = ["-O3", "-march=x86-64-v3"]

def run(argv):
    return subprocess.run(argv, check=True, text=True, capture_output=True).stdout

def read_profile(path):
    with (path/"instructions.tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))

def shapes(rows):
    return [(r["shape"], [int(r[k]) for k in ("rows","width","gap")], int(r["digest"]))
            for r in rows if r["role"] == "word"]

cases = shapes(read_profile(selected))
assert cases == shapes(read_profile(previous))
subjects, bindings, checks = {}, {}, []
roles = {"bulk": (selected,"word"), "previous": (previous,"word"),
         "cpp": (selected,"cpp"), "rust": (selected,"rust")}
layouts = ("clock-first","clock-padded")
spacing = out/"spacing.S"
spacing.write_text(".text\n.p2align 4\n.fill 193,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
run([cxx, "-c", spacing, "-o", out/"spacing.o"])
for role, (profile, original_role) in roles.items():
    obj = profile/original_role/("body.a" if role == "rust" else "body.o")
    addresses = set()
    for layout in layouts:
        exe = out/(role+"-"+layout)
        objects = [profile/"clock.o"]
        if layout == "clock-padded":
            objects.append(out/"spacing.o")
        run([cxx, *flags, *objects, obj, "-lm", "-ldl", "-pthread", "-o", exe])
        symbols = [line.split() for line in run(["nm","-n",exe]).splitlines()
                   if line.endswith(" T join_work")]
        [(addr, _, _)] = symbols
        addresses.add(addr)
        name = role+"/"+layout
        subjects[name] = str(exe.resolve())
        bindings[name] = {"body":str(obj), "clock":str(profile/"clock.o"),
                          "profile":json.loads((profile/"profile.json").read_text()),
                          "worker":"join_work", "worker_address":addr}
        for label, args, digest in cases:
            got, elapsed = map(int, run([exe,*map(str,args), "1"]).split())
            assert got == digest and elapsed > 0, (name,label,got,digest,elapsed)
            checks.append({"role":role,"layout":layout,"case":label,"args":args,"digest":got})
    assert len(addresses) == len(layouts), (role, addresses)

config = {"candidate":"bulk", "baselines":["previous","cpp","rust"], "layouts":layouts,
          "labels":[label for label,_,_ in cases], "case_args":[args for _,args,_ in cases],
          "case_sizes":[n*w + max(0,n-1)*gap for _,(n,w,gap),_ in cases],
          "min_pilot_service_ns":30000000, "samples":"join-clock-samples", "stage":"slice-join-clock", "seed":105013,
          "region":"One complete join worker with result allocation; setup, digest and destruction are outside its clock."}
for name, data in (("subjects",subjects),("bindings",bindings),("controls",checks),("clock-config",config),
                   ("digests",{str(i):v for i,(_,_,v) in enumerate(cases)})):
    (out/(name+".json")).write_text(json.dumps(data, indent=2)+"\n")
print(f"{len(subjects)} layout bindings, {len(checks)} complete shape controls")
