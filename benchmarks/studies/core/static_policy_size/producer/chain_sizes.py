"""Isolate the C++ branch spelling with the same private templates and C ABI."""
import csv
import argparse
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--out", required=True, type=Path)
parser.add_argument("--nominal", type=int, choices=(1, 8, 32), nargs="+", default=(1, 8, 32))
args = parser.parse_args()
out = args.out.resolve()
rows = []
for n in args.nominal:
    src = out / f"control-{n}.cc"
    original = src.read_text()
    before, _, _ = original.partition("    switch (tag) {")
    clauses = [f"    if (tag == {i}) return finish<{'Word' if i==0 else 'Policy'+str(i)}>({i}, x, out);"
               for i in range(n+1)]
    chain = out / f"chain-{n}.cc"
    chain.write_text(before + "\n".join([*clauses, "    return false;", "}", ""]))
    for level in ("-O3", "-Os"):
        obj = out / f"chain-{n}-{level[1:]}.o"
        subprocess.run(["g++", "-std=c++17", level, "-fPIC", "-fno-exceptions", "-fno-rtti",
                        "-c", chain, "-o", obj], check=True)
        sections = subprocess.check_output(["size", "-A", "-d", obj], text=True)
        (out / f"chain-{n}-{level[1:]}.sections").write_text(sections)
        s = {r.split()[0]: int(r.split()[1]) for r in sections.splitlines() if r.lstrip().startswith(".")}
        code = sum(v for k,v in s.items() if k.startswith((".text", ".rodata", ".data", ".bss")))
        profile = 3 if level == "-O3" else 4
        vive_raw = out / f"ordinary-{n}-{profile}.object-text"
        chain_raw = out / f"chain-{n}-{level[1:]}.object-text"
        for o,b in [(out / f"ordinary-{n}-{profile}.o",vive_raw),(obj,chain_raw)]:
            subprocess.run(["objcopy","-O","binary","--only-section=.text",o,b],check=True)
        rows.append([n,level,s.get(".text",0),code,chain_raw.read_bytes()==vive_raw.read_bytes()])
with (out / "chain.tsv").open("w") as file:
    table = csv.writer(file, delimiter="\t", lineterminator="\n")
    table.writerow(["nominal", "gcc_level", "text", "code_and_data", "object_text_equals_vive"])
    table.writerows(rows)
