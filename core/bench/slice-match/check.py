"""Compare borrowed slice matching with stock Rust and inspect original native residents."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
MAX = 2**64 - 1


def rank(n, i, shape):
    if shape == 1:
        return ((n-i) & MAX) >> 1
    if shape == 2 and i == (n-1) & MAX:
        return 0
    return 2 if shape == 3 else i >> 1


def allocation_trace(args, denied):
    n, k, offset, shape, mode, _ = args
    planned = []
    for count, start, change in [(n, 0, 0)] + ([(k, offset, mode)] if mode != 3 else []):
        if count:
            planned.append(None)
        for i in range(count):
            value = rank(n, (start+i) & MAX, shape)
            if change == 1 and i == 0 or change == 2 and i+1 == count:
                value ^= 1024
            planned.append(value)
    stopped = 0 <= denied < len(planned)
    signed = planned[:denied] if stopped else planned
    released = [(i, 16, v) for i, v in enumerate(signed) if v is not None]
    return stopped, denied+1 if stopped else len(planned), released


def invoke(exe, cases, *args):
    text = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    return sp.check_output([exe, *args], input=text, text=True).splitlines()


def reference(entry, args, denied):
    policy = ["--deny-allocation", str(denied)] if denied >= 0 else []
    out = sp.check_output([BIN/"nativeC", "reference", HERE/"probe.vive", entry,
                           *map(str, args), *policy, "--fuel", "3000000"])
    return json.loads(out)


def sample_cases():
    for n in (0, 1, 3, 7, 13):
        for k, offset in product(sorted({0, 1, 2, n//2, n, n+1}),
                                 sorted({0, 1, n//2, n, n+1, MAX})):
            yield from ((n, k, offset, shape, mode, op) for shape, mode, op in product(range(4), range(4), range(10)))


def refusals(tmp):
    imp = os.path.relpath(CORE/"std/slice_match.vive", tmp)
    bad = [
        ("record Item order rank:word payload:word derive copy forget\n"
         "proc bad in a:slice<Item> b:slice<Item> same?:word ok = same err =\n"
         "  call slice_equal<Item> a b same else miss\n  return ok", "key bound"),
        ("proc bad in vec:Vector<word> ok = err =\n"
         "  locals data:slice<word> pat:slice<word> rest:slice<word> n:word\n"
         "  slice.open data vec 0 0 else no_data\n  slice.open pat vec 0 0 else no_pattern\n"
         "  call slice_strip_prefix<word> data pat rest else miss\n  drop pat\n"
         "  drop data\n  slice.len n rest\n  fault\nno_data:\n  fault\nno_pattern:\n  fault", "live read span or reference"),
        ("proc bad in data:slice<word> pat:slice<word> rest?:slice<word>@pat ok = rest err =\n"
         "  call slice_strip_suffix<word> data pat rest else miss\n  return ok", "must derive from"),
    ]
    for src, reason in bad:
        path = tmp/"bad.vive"
        path.write_text(f"import {imp}\n" + src + "\nmiss:\n  fault\nend\n")
        r = sp.run([BIN/"vive", "check", path], text=True, capture_output=True)
        assert r.returncode == 1 and reason in r.stderr, (reason, r.stderr)
    return len(bad)


def build(tmp, sanitize):
    stock = tmp/"stock"
    sp.run([os.getenv("RUSTC", "rustc"), "--edition=2021", "-O", HERE/"stock.rs", "-o", stock], check=True)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    for entry, alias, unit, driver, exe in [
        ("match_trace", "vive_match", "unit.c", "audit.c", "native"),
        ("ticket_order", "vive_tickets", "ticket.c", "tickets.c", "tickets"),
    ]:
        (tmp/unit).write_bytes(sp.check_output([BIN/"nativeC", "export", HERE/"probe.vive", entry, alias]))
        sp.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", tmp, "-I", CORE/"runtime",
                HERE/driver, "-o", tmp/exe], check=True)
    return stock, tmp/"native", tmp/"tickets"


def check(tmp, sanitize):
    rejects = refusals(tmp)
    stock, native, tickets = build(tmp, sanitize)
    focused = [(7, 3, 0, 0, 0, 3), (7, 3, 4, 0, 0, 4), (7, 3, 1, 0, 3, 0),
               (7, 7, 0, 2, 3, 5), (0, 1, 0, 1, 0, 0)]
    cases = sorted(set(sample_cases()).union(focused))
    answers = dict(zip(cases, invoke(stock, cases), strict=True))
    # Replay every denied allocation in representative separate and overlapping histories.
    histories = [(*a, -1) for a in cases]
    for a in focused:
        histories.extend((*a, i) for i in range(allocation_trace(a, -1)[1]+1))
    refs = 0
    for i, (case, line) in enumerate(zip(histories, invoke(native, histories), strict=True)):
        *params, denied = case
        stopped, calls, owners = allocation_trace(params, denied)
        ok, h = (0, 0) if stopped else map(int, answers[tuple(params)].split())
        flag, word, attempts, *events = line.split()
        assert (int(flag), int(word), int(attempts)) == (ok, h, calls), (case, line, (ok, h, calls))
        assert sorted(tuple(map(int, v.split(","))) for v in events) == owners, (case, events, owners)
        if i % 257 == 0 or denied >= 0:
            assert reference("match_trace", params, denied) == dict(status="ok" if ok else "err", result=h if ok else None)
            refs += 1
    ticket_cases = [(n, shape, d) for n, shape in product((0,1,2,7,13), range(4))
                    for d in range(-1, n+int(n != 0)+1)]
    for i, ((n, shape, denied), line) in enumerate(zip(ticket_cases, invoke(tickets, ticket_cases), strict=True)):
        ids = [rank(n, j, shape) for j in range(n)]
        count = n+int(n != 0)
        stopped = 0 <= denied < count
        owners = [(j+1,16,j) for j in range(n) if not stopped or j+1 < denied]
        flag, word, calls, *events = line.split()
        h = 0 if stopped else int(ids == sorted(ids))
        assert (int(flag), int(word), int(calls)) == (not stopped, h, denied+1 if stopped else count)
        assert sorted(tuple(map(int, v.split(","))) for v in events) == owners
        if i % 9 == 0:
            assert reference("ticket_order", [n,shape], denied) == dict(status="err" if stopped else "ok", result=None if stopped else h)
            refs += 1
    summary, = invoke(native, histories, "--summary")
    views, reads, aliases = map(int, summary.split())
    assert views and reads and aliases
    print(len(cases), "stock match cases;", len(histories), "native match histories;", len(ticket_cases),
          "mandatory-resource histories;", refs, "Reference;", rejects, "checker refusals;", views,
          "stripped views;", reads, "original payload pointers;", aliases, "nonempty overlapping pattern loans")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as d:
        check(Path(d).resolve(), ap.parse_args().sanitize)
