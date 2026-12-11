"""Compare range edits on distinct strings with Rust, including both live backings."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import os
import sys

from check import MAX, run

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call

HERE = Path(__file__).resolve().parent


def cases():
    rows = set()
    for left, right in (("", ""), ("a", "🙂"), ("A¢中🙂z", "πB😃"), ("b\0c", "\0¢βz")):
        dest, donor = left.encode(), right.encode()
        n, m = len(dest), len(donor)
        coords = list(product([*range(n + 2), MAX], repeat=2))
        slices = list(product([*range(m + 2), MAX], repeat=2))
        for i, (lo, hi) in enumerate(coords):
            for j, (first, stop) in enumerate(slices):
                if lo <= hi and first <= stop and i % 5 == j % 5 or (i + 3*j) % 23 == 0:
                    rows.add((0, lo, hi, first, stop, 0, MAX, dest, donor))
            for first, stop in ((0,m), (0,0), (1,m), (m,0), (m,MAX)):
                rows.add((16, lo, hi, first, stop, 1, MAX, dest, donor))
    dest = bytes(33 + (i*17)%89 for i in range(81))
    donor = bytes(35 + (i*11)%85 for i in range(97))
    for n, m in ((0,17), (7,13), (8,16), (9,17), (17,43), (29,17), (81,97)):
        for lo in {0, 1, min(n,7), n//2, max(0,n-3),n}:
            for hi in {lo, min(n,lo+1), min(n,lo+8), min(n,lo+19), n}:
                for first in {0,1,7}:
                    for width in {0,1,7,8,9,15,16,m-first,max(0,n-hi+hi-lo-1),n-lo,n-lo+1}:
                        if 0 <= width <= m-first:
                            for extra in (0,17):
                                rows.add((extra,lo,hi,first,first+width,0,MAX,dest[:n],donor[:m]))
                                if hi == lo:
                                    rows.add((extra,lo,MAX,first,first+width,1,MAX,dest[:n],donor[:m]))
    for left, right in ((b"ok", b"no"), (b"\xff",b"ok"), (b"ok",b"\xe2\x82"), (b"\xf0\x80\x80\x80",b"")):
        for extra in (0,1 << 63,MAX):
            rows.add((extra,0,1,0,len(right),0,MAX,left,right))
    return sorted(rows)


def wire(rows):
    return "".join(" ".join(map(str, row[:7]))+" "+(row[7].hex() or "-")+" "+(row[8].hex() or "-")+"\n" for row in rows)


def build(issuer, out, mode, flags):
    target = out / mode
    target.mkdir()
    source = HERE / "replace.vive"
    options = []
    if mode != "release":
        hook = "private proc checkpoint in val phase:word val tag:word ok = err =\n  return ok\nend"
        observed = source.read_text().replace("../../std/utf8_view.vive",os.path.relpath(HERE / "../../std/utf8_view.vive",target))
        assert hook in observed
        source = target / "replace.vive"
        source.write_text(observed.replace(hook,"private foreign trusted nounwind proc checkpoint c replacement_checkpoint in phase:word tag:word ok = err ="))
        options = ["--trust-foreign-module",source]
    unit = run([issuer / ".lake/build/bin/nativeC","export",source,"replace_history","vive_replace",*options]).stdout
    (target / "unit.c").write_text(unit)
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",target,HERE/"replace_host.c","-o",target/"run"])
    return target


def qualify(issuer, out):
    out.mkdir()
    checked = run([issuer/".lake/build/bin/vive","check",HERE/"replace.vive"]).stdout.strip()
    rust = os.environ["RUSTC"]
    version = run([rust,"--version"]).stdout.strip()
    assert version.startswith("rustc 1.88.0 ")
    run([rust,"--edition=2021","-O",HERE/"replace.rs","-o",out/"rust"])
    normal = cases()
    initial = run([out/"rust"],wire(normal)).stdout.splitlines()
    denials = []
    for i,(row, result) in enumerate(zip(normal,initial,strict=True)):
        if i%7 == 0:
            denials.extend((*row[:6],denied,*row[7:]) for denied in range(int(result.split()[1])))
    rows = normal + denials
    tape = wire(rows)
    (out/"histories.tsv").write_text(tape)
    stock = run([out/"rust"],tape).stdout
    (out/"rust.txt").write_text(stock)
    expected = stock.splitlines()
    observers = {}
    for mode, flags in (("release",["-O3"]), ("observed",["-O3","-DOBSERVED"]),
                        ("fatal",["-O2","-DOBSERVED","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        target = build(issuer,out,mode,flags)
        native = run([target/"run"],tape)
        (target/"frames.txt").write_text(native.stdout)
        (target/"backings.txt").write_text(native.stderr)
        for i,(want, actual) in enumerate(zip(expected,native.stdout.splitlines(),strict=True)):
            assert want == actual,(i,rows[i],mode,want,actual)
        if mode != "release":
            refused, kept, moved = map(int,native.stderr.split())
            observers[mode] = dict(refused=refused,kept=kept,moved=moved)
    assert observers["observed"] == observers["fatal"]
    dispositions, geometry = Counter(), Counter()
    refs = []
    every = max(1,len(normal)//145)
    denied_every = max(1,len(denials)//65)
    for i,(row,line) in enumerate(zip(rows,expected,strict=True)):
        extra,lo,hi,start,stop,insert,deny,dest,donor = row
        tokens = line.split()
        ok, attempts = map(int,tokens[:2])
        frame = bytes.fromhex(tokens[2]) if ok else b""
        if ok:
            tag = int.from_bytes(frame[:8],"little")
            dispositions[("insert" if insert else "replace")+f"-{tag}"] += 1
            if tag == 0:
                end = lo if insert else hi
                growth = stop-start-(end-lo)
                tail = len(dest)-end
                kind = "shrink" if growth<0 else "equal" if growth==0 else "grow-within-tail" if growth<tail else "grow-at-tail" if growth==tail else "grow-beyond-tail"
                geometry[kind] += 1
        else:
            dispositions["setup-refused"] += 1
        selected = i%every == 0 if i < len(normal) else (i-len(normal))%denied_every == 0
        if selected:
            fields = (*row[:7], ok, attempts, len(dest), len(donor), *dest, *donor, *frame)
            size = 40 + len(dest) + 3 * len(donor) + 1
            args = ("hex:" + dest.hex(), "hex:" + donor.hex(), "hex:" + "a5" * size, *row[:6])
            call = Call("replace_history", args, frame[0] if ok else None,
                        after=frame.ljust(size, b"\xa5"), fuel=4_000_000,
                        deny=-1 if deny == MAX else deny, attempts=attempts)
            refs.append((fields, call))
    count = check_history(issuer, HERE/"replace.vive", out, refs)
    ref = f"{count} complete two-string frames"
    assert len(geometry)==5 and len(dispositions)==7
    q = dict(source=run(["git","-C",HERE,"rev-parse","HEAD"]).stdout.strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).stdout.strip(),
             rust=version,checked=checked,ordinary=len(normal),denied=len(denials),dispositions=dispositions,geometry=geometry,backings=observers["observed"],reference=ref)
    (out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
    print(q)


if __name__ == "__main__":
    qualify(*map(Path,sys.argv[1:]))
