"""Process and trace helpers shared by the linked-list receivers."""
import subprocess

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
