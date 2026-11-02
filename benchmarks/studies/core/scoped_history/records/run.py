#!/usr/bin/env python3
"""Repeat a bounded record observer or its full historical schedule."""
import argparse
import ctypes as C
import itertools
import json
from pathlib import Path
import platform
import random
import sys
import subprocess

sys.path.insert(0, str(Path(__file__).resolve().parent))
from frames import P, U, MAX, buffer, call, function
from prepare import CACHE, CORE, FIELDS, HISTORICAL_JOIN, JOIN_ROLES, PARENTS

LEAF = {
    "initial": ("prior", "candidate", "rust", "cpp"),
    "small": ("candidate", "short_threshold", "rust", "cpp"),
    "row": ("candidate", "room_threshold", "row_control", "rust", "cpp"),
    "fitted": ("prior", "candidate", "fitted", "rust", "cpp"),
    "frozen": ("before", "after", "rust", "cpp"),
    "tails": ("after","short-tail","fitted-complete","rust","cpp"),
    "remainders": ("after","residual","unsigned-extent","rust","cpp"),
}
RUST = {"small": ("prior", "candidate", "short_threshold", "rust", "cpp"),
        "room": ("prior", "candidate", "room_threshold", "rust", "cpp")}


def join_oracle(root, data, left, right, pos, limit, seed, mode, fail):
    def walk(view, pos, initial):
        value = initial
        while pos < limit:
            if pos + 2 > len(view): return 4, pos, value
            value = int.from_bytes(view[pos:pos+2], "big")
            pos += 2
            if pos + 4 > len(view): return 8, pos, value
            value = int.from_bytes(view[pos:pos+4], "little")
            pos += 4
        return 0, pos, value

    def arm(view, value, threshold):
        return (True, view[0]) if value < threshold and view else (False, value ^ 37)

    x, y = seed, seed ^ 123
    start, value, mark = pos, seed, 0
    if root == "branch_join" and not mode:
        return int(walk(data, pos, seed)[0] == 0), pos, seed, seed, seed
    if root in ("before_join", "two_loops"):
        mark, pos, value = walk(data, pos, value)
        if root == "two_loops": x ^= value
    status = 16 if not mode else 255
    if mode and not fail:
        l, x = arm(left, x, 116)
        r, y = arm(right, y, 144)
        status = int(l) + 2*int(r)
    if root == "after_join": mark, pos, value = walk(data, start, x)
    if root == "two_loops": mark, pos, value = walk(left, start, y)
    return status*16 + mark, pos, value, x, y


def grade_parents(libfile, nframes):
    lib = C.CDLL(str(libfile))
    lib.creation_count.restype = C.c_uint
    lib.inject_failure.argtypes = [C.c_int]
    stats = {}
    for index, name in enumerate(PARENTS):
        fn = function(lib, name, [P,C.c_size_t,P,C.c_size_t,P,C.c_size_t,U,U,U,U], 5)
        rng = random.Random(50942 + index)
        outcomes, launches, failures = {}, 0, 0
        for i in range(nframes):
            n = rng.choice([0,1,2,4,5,6,9,11,24,63,128,385,1537])
            m, z = rng.choice([0,1,4,9,23,63,387]), rng.choice([0,1,6,17])
            data, left, right = (bytes(rng.randrange(256) for _ in range(length)) for length in (n,m,z))
            pos = rng.choice([0,1,2,n//2,n,n+1,MAX-1,MAX])
            limit = rng.choice([0,1,2,6,12,n,n+10,m,MAX])
            seed = rng.choice([0,19,38,100,114,115,116,128,143,144,200,254,MAX,rng.getrandbits(64)])
            mode = int(i % 5 != 0)
            fail = bool(mode and i % 11 == 0)
            lib.inject_failure(fail)
            old = lib.creation_count()
            a, b, c = map(buffer, (data, left, right))
            want = join_oracle(name, data, left, right, pos, limit, seed, mode, fail)
            got = call(fn, [a,n,b,m,c,z,pos,limit,seed,mode], 5)
            if got != want or lib.creation_count() != old+mode or (bytes(a),bytes(b),bytes(c)) != (data,left,right):
                raise AssertionError((name,i,got,want))
            status = want[0] // 16 if name != "branch_join" or mode else 16
            outcomes[str(status)] = outcomes.get(str(status), 0) + 1
            launches += mode
            failures += fail
        stats[name] = {"frames": nframes, "launch_attempts": launches, "injected_failures": failures, "outcomes": outcomes}
    return stats


def record_shapes(family, profile, targets):
    """Enumerate the historical scalar workloads in their recorded order."""
    counts = (1,16,256,4096) if profile in ("initial","frozen") else (1,2,4,16,256,4096)
    shapes = []
    if family == "leaf":
        shapes = [("links",n,tail,target) for target in targets
                  for n in (0,1,16,64,256,1024,8192) for tail in (("fit",) if n == 0 else ("fit","short-first"))]
    shapes.extend((root,n,tail,target) for target in targets for root in FIELDS
                  for n in counts for tail in ("fit","short-first","short-second","early"))
    return shapes


def cohort(args):
    if args.family == "joined":
        roles = tuple(args.arm or (HISTORICAL_JOIN if args.historical else JOIN_ROLES))
        shapes = list(itertools.product(PARENTS, (1,64,65536), ("fit","partial"), ("skip","fork","refuse"))) if args.original else [
            ("before_join",4096,"fit","fork"), ("after_join",4096,"fit","fork"),
            ("two_loops",65536,"fit","fork"), ("two_loops",65536,"fit","skip"),
            ("two_loops",64,"partial","refuse"), ("branch_join",64,"fit","fork")]
        grade = {arm: grade_parents(args.cache/"joined"/arm/"records.so", args.frames or (1500 if args.original else 24))
                 for arm in roles}
        return roles, shapes, grade
    tables = RUST if args.family == "rust" else LEAF
    profile = args.profile or ("room" if args.family == "rust" else "fitted")
    roles = tuple(args.arm or tables[profile])
    shapes = record_shapes(args.family, profile, args.target or ("generic","native"))
    if not args.original:
        shapes = [s for s in shapes if s[:3] in (("links",64,"fit"),("last_field",4096,"short-second"),
                  ("root_partial",16,"short-first"),("last_record",1,"fit"),("last_record",4096,"fit"))]
    grade = {}
    if args.family == "rust":
        for target in args.target or ("generic","native"):
            line = subprocess.check_output([args.cache/"rust"/profile/target], text=True).strip()
            if line != "36000 replay results per arm": raise AssertionError(line)
            grade[target] = line
    if args.family == "leaf" and profile in ("tails","remainders"):
        for target in args.target or ("generic","native"):
            line = subprocess.check_output([args.cache/"leaf"/target/(profile+"-grade")], text=True).strip()
            if line != "48000 scalar results per arm": raise AssertionError(line)
            grade[target] = line
    return roles, shapes, grade


def invoke(args, shape, role):
    root, n, tail, last = shape
    prefix = []
    if args.cpu:
        cpus = args.cpu if args.family == "joined" and last == "fork" else args.cpu.split(",")[0]
        prefix = ["taskset", "-c", cpus]
    if args.family == "joined":
        calls = args.calls or ((48 if last == "fork" else min(45000,max(72,1600000//n))) if args.original else (12 if last == "fork" else 512))
        directory = args.cache/"joined"
        argv = [directory/"clock", directory/role/"records.so", "vive_"+root, str(n), tail, last, str(calls)]
    else:
        table = RUST if args.family == "rust" else LEAF
        profile = args.profile or ("room" if args.family == "rust" else "fitted")
        names = FIELDS if args.family == "rust" else ("links", *FIELDS)
        exe = args.cache/"rust"/profile/last if args.family == "rust" else args.cache/"leaf"/last/profile
        full_calls = max(1500,65000//max(1,n//4)) if args.family == "rust" else max(1200,100000//max(1,n//6))
        calls = args.calls or (full_calls if args.original else 2048)
        argv = [exe, str(table[profile].index(role)), str(names.index(root)), str(n), tail, str(calls)]
    values = tuple(map(int, subprocess.check_output([*prefix,*argv], text=True).split()))
    if values[1] != calls or (len(values) == 4 and values[3] != calls*(last != "skip")):
        raise AssertionError((shape,role,calls,values))
    return values


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("joined","leaf","rust"))
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--original", action="store_true")
    p.add_argument("--historical", action="store_true", help="run the five original joined parent arms")
    p.add_argument("--profile", choices=(*LEAF, "room"))
    p.add_argument("--target", choices=("generic","native"), action="append")
    p.add_argument("--case", action="append", help="ROOT/N/TAIL/MODE or ROOT/N/TAIL/TARGET")
    p.add_argument("--arm", action="append")
    p.add_argument("--rounds", type=int)
    p.add_argument("--calls", type=int)
    p.add_argument("--frames", type=int)
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--seed", type=int, default=78117)
    p.add_argument("--cpu", help="Linux physical CPU pair, for example 12,14")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    roles, shapes, grade = cohort(args)
    if args.case:
        shapes = [shape for shape in shapes if "/".join(map(str, shape)) in args.case]
        if len(shapes) != len(set(args.case)): p.error("unknown shape in this schedule")
    default = {"joined": 13, "rust": 15, "leaf": 17 if args.profile == "initial" else 19}[args.family]
    rounds = 1 if args.check_only else args.rounds or (default if args.original else 3)
    rng = random.Random(args.seed)
    rows = []
    for block in range(rounds):
        order = shapes.copy()
        rng.shuffle(order)
        for shape in order:
            jobs = list(roles)
            rng.shuffle(jobs)
            answers = set()
            for role in jobs:
                ns, calls, answer, *starts = invoke(args, shape, role)
                answers.add(answer)
                row = {"block": block, "root": shape[0], "records": shape[1], "tail": shape[2],
                       "profile": shape[3], "arm": role, "calls": calls, "answer": answer}
                if starts: row["launch_attempts"] = starts[0]
                if not args.check_only: row["ns"] = ns
                rows.append(row)
            if len(answers) != 1: raise AssertionError((shape,answers))
    result = {"family":args.family,"stage":args.profile,"original":args.original,"seed":args.seed,
              "rounds":rounds,"arms":roles,"cpu":args.cpu,"platform":platform.platform(),
              "tools":json.loads((args.cache/"toolchain.json").read_text()),"grades":grade,"rows":rows}
    if args.out: args.out.write_text(json.dumps(result, separators=(",",":")) + "\n")
    print(args.family, rounds, "blocks,", len(shapes), "shapes,", len(rows), "qualified observations")


if __name__ == "__main__":
    main()
