"""Process and trace helpers shared by the linked-list receivers."""
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call


def check_events(issuer, source, entry, out, rows, *, filename="reference.tsv"):
    """Replay native.c's five scalar inputs, denial, result and full event image."""
    def call(row):
        deny, ok, length, *events = row[5:]
        dst, after = word_view(events, 80)
        return Call(entry, (dst, *row[:5]), length if ok else None,
                    after=after, fuel=1_000_000, deny=-1 if deny == 999 else deny)

    return check_history(issuer, source, out, ((row, call(row)) for row in rows), filename=filename)


def reference(issuer, source, entry, out, rows):
    count = check_events(issuer, source, entry, out, rows)
    return f"{count} linked list traces with complete custody and output images"

def run(argv, stdin=None):
    p = subprocess.run(argv, input=stdin, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-350:], p.stderr[-2000:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str, row))+"\n" for row in rows)

def unpack(line):
    left, right = line.split("|")
    return list(map(int, left.split())), [tuple(map(int, item.split(":"))) for item in right.split()]
