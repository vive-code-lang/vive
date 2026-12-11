import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call


def check_retain(issuer, source, out, rows):
    def call(kind, n, order, mask, halt, denied, ok, *events):
        entry = ("map_case", "set_case", "held_case", "held_set_case")[kind]
        dst, after = word_view(events, 4 * n + 4)
        return Call(entry, (dst, n, order, mask, halt), len(events) if ok else None,
                    after=after, fuel=2_000_000, deny=-1 if denied == 999 else denied)

    count = check_history(issuer, source, out, ((row, call(*row)) for row in rows))
    return f"{count} complete ordered retain traces"


def run(argv, inp=None):
    p = subprocess.run(argv, input=inp, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-350:], p.stderr[-2000:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str, row))+"\n" for row in rows)

def products(issuer, src, proc, path, extra=()):
    path.mkdir(exist_ok=True)
    export = issuer/".lake/build/bin/nativeC"
    (path/"unit.c").write_text(run([export,"export",src,proc,"vive_"+proc]))
    for name, flags in (("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        run([os.environ["CC"],*flags,"-std=c11","-DPROBE=vive_"+proc,*extra,
             "-I",issuer/"runtime","-I",path,here/"native.c","-o",path/name])
