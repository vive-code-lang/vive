"""Compile the typed host leaf and validate original strings without packing."""
import argparse
import csv
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
SOURCE = "crates/query/src/planner/index_selection/conditions.rs"


METHODS = ("original-rust", "short-circuit-rust", "native-rust-binding", "schema-text-bound",
           "bound-keys", "bind-and-compare")


def build_host(core, rust_repo, output, rustc="rustc"):
    source = subprocess.check_output(["git", "show", f"{PIN}:{SOURCE}"], cwd=rust_repo, text=True)
    helper = source[source.index("pub fn can_be_ordered_by_index("):source.index("/// Equality-fixed scalar fields")]
    prelude = (HERE / "borrowed_harness.rs").read_text().split("fn main() {")[0].replace("__RUST_HELPER__", helper)
    root = HERE.parents[2]
    port = root / "ports/defradb/index_order_prefix"
    programs = [output.parent / name for name in ("ordering.vive", "keys.vive")]
    for path in programs:
        path.write_bytes((port / path.name).read_bytes())
    subprocess.run([root / "vive", "migrate", "--write", *programs], check=True)
    libraries = output.parent / "rust-bindings"
    env = os.environ | {"RUSTC": str(rustc), "VIVE_RUST_LIB_DIR": str(libraries)}
    def emit(module, file, entry, *options):
        binding = subprocess.check_output([core / "tools/rust_host.py", "export", output.parent / file, entry, *options],
                                          env=env, text=True)
        return f"mod {module} {{\n{binding}\n}}\n"
    modules = [emit(name, "ordering.vive", "ordering_host", "--host", f"super::DirectHost<{policy}>",
                    "--members", port / "members.txt") for name, policy in (("plain", "false"), ("short", "true"))]
    modules.append(emit("keys", "keys.vive", "ordering_keys"))
    program = output.with_suffix(".rs")
    program.write_text(prelude + "".join(modules) + (HERE / "host_harness.rs").read_text())
    flags = ["--edition=2021", "-Awarnings", "-Copt-level=3", "-Ccodegen-units=1", "-Clto=off"]
    subprocess.run([rustc, "-L", libraries, *flags, program, "-o", output], check=True)
    return flags


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rust-repo', type=Path, required=True)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--bench', action='store_true')
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-direct-host-') as tmp:
        root = Path(tmp)
        binary, cases = root/'run', root/'cases.txt'
        flags = build_host(CORE, args.rust_repo, binary)
        with args.corpus.open() as incoming,cases.open('w') as output:
            count=0
            for line in incoming:
                case=json.loads(line); usable,reverse=case['expected']
                fields=[str(1+int(reverse) if usable else 0),str(len(case['order'])),str(len(case['index']))]
                for path,desc in case['order']:
                    fields.extend([str(len(path)),str(int(desc)),*('x'+s.encode().hex() for s in path)])
                for name,desc in case['index']: fields.extend([str(int(desc)),'x'+name.encode().hex()])
                output.write(' '.join(fields)+'\n');count+=1
        with cases.open() as incoming:
            checked=subprocess.check_output([str(binary),'check'],stdin=incoming,text=True)
        rows=[]
        if args.bench:
            raw=subprocess.check_output([str(binary),'bench','7','2000000'],text=True)
            rows=[dict(fields=int(n),kind=k,method=METHODS[int(m)],repeat=int(r),iterations=2000000,elapsed_ns=int(ns)) for n,k,m,r,ns in csv.reader(raw.splitlines())]
    report=dict(rust_revision=PIN,checks=checked.strip(),cases=count,rustc=subprocess.check_output(['rustc','--version'],text=True).strip(),flags=flags,host=platform.platform(),scope='Original String/Vec names, prepared field keys and separately timed query binding. Local structural fixtures, not actual query crate integration.',timings=rows)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(checked.strip());print(f'{len(rows)} timing rows')
if __name__=='__main__': main()
