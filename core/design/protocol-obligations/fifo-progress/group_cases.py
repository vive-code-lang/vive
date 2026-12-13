# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent finite FIFO scheduler and native controls for the forked profile."""
from functools import lru_cache
from itertools import product
import json


def scripts(alphabet):
    return [ops for size in range(3) for ops in product(alphabet, repeat=size)]


def workers_source(names, roles, scripts_):
    left, right = names
    shape = "left:word right:word"
    cut = " ".join(["left", *("@" + side for side in roles[0])])
    parts = ["import std.channel", "", f"pub proc main in left right @tx @rx ok {shape} err {shape} !{{spawn}}",
             "  set left 11", "  set right 0", f"  fork {left} {right} with {cut} -> done failed",
             "done:", "  return ok", "failed:", "  return err", "end"]
    for name, ends, actions in zip(names, roles, scripts_):
        args = " ".join(["value:word", *("@" + side for side in ends)])
        close = ["  channel.close-" + side for side in ends]
        parts += ["", f"proc {name} in {args} ok value:word err value:word"]
        parts.extend(f"  channel.{op} value else failed" for op in actions)
        parts += [*close, "  return ok"]
        if actions:
            parts += ["failed:", *close, "  return err"]
        parts.append("end")
    return "\n".join(parts) + "\n"


def may_strand(roles, scripts_):
    exits = [tuple("close-" + side for side in ends) + ("return",) for ends in roles]

    @lru_cache(maxsize=None)
    def explore(left, right, tx, rx, full):
        if not left and not right:
            return False
        ready = False
        children = []
        for side, remaining in enumerate((left, right)):
            if not remaining:
                continue
            op, tail = remaining[0], remaining[1:]

            def add(actions, tx_open, rx_open, filled):
                jobs = [left, right]
                jobs[side] = actions
                children.append((*jobs, tx_open, rx_open, filled))

            if op.startswith("close-") or op == "return":
                add(tail, tx and op != "close-tx", rx and op != "close-rx", full and op != "close-rx")
                ready = True
                continue
            add(exits[side], tx, rx, full)  # An injected I/O error takes the cleanup path.
            sends = op.endswith("send")
            if (sends and not rx) or (not sends and not full and not tx):
                ready = True   # Peer closed, so the same refusal is available with reliable I/O.
            elif sends != full:
                ready = True
                add(tail, tx, rx, sends)
            elif op.startswith("try-"):
                ready = True
        return not ready or any(explore(*child) for child in children)

    return explore(*(tuple(s) + end for s, end in zip(scripts_, exits)), True, True, False)


def suite(core, here, out, lean, record):
    screen = [lean, "--run", here / "Screen.lean", "group"]
    native = core / ".lake/build/bin/nativeC"
    corpus = out / "group-corpus"
    corpus.mkdir(exist_ok=True)
    send, recv = ("send", "try-send"), ("recv", "try-recv")
    families = [(("tx",), ("rx",), x, y) for x in scripts(send) for y in scripts(recv)]
    for both in scripts((*send, *recv)):
        families += [(("tx", "rx"), (), both, ()), ((), ("tx", "rx"), (), both)]
    expected = {}
    for ix, (l, r, xs, ys) in enumerate(families):
        path = corpus / f"pair-{ix}.vive"
        path.write_text(workers_source(("left_task", "right_task"), (l, r), (xs, ys)))
        expected[str(path)] = "stranded" if may_strand((l, r), (xs, ys)) else "deadlock-free"
    stdout, _ = record("group-corpus", [*screen, "24", *expected], timeout=300)
    lines = stdout.splitlines()
    assert len(lines) == len(expected)
    rows = dict(line.split("\t", 1) for line in lines)
    assert rows.keys() == expected.keys()
    for name, want in expected.items():
        assert rows[name].startswith(want), (name, want, rows[name])
    (out / "group-corpus.tsv").write_text("source\texpected\tobserved\n" + "".join(
        f"{name}\t{expected[name]}\t{rows[name]}\n" for name in expected))

    stream = core / "bench/native/channel-stream.vive"
    nested, stuck, busy = (here / name for name in ("nested-stream.vive", "stranded-join.vive", "busy.vive"))
    for n, source, want in ((13, stream, "inconclusive"), (14, stream, "deadlock-free"),
                            (22, nested, "deadlock-free"), (4, stuck, "inconclusive"),
                            (5, stuck, "stranded"), (16, busy, "inconclusive")):
        got, _ = record(f"bound/{source.stem}/{n}", [*screen, str(n), source], timeout=120)
        assert got.split("\t")[1].startswith(want)
    for source, n, reason in ((stuck, 24, "stranded"), (busy, 16, "inconclusive"),
                              (stream, 13, "inconclusive")):
        stdout, err = record(f"required-refusal/{source.stem}", [*screen, "emit", str(n), source], expect=1)
        assert not stdout and reason in err

    for source in (stream, nested, stuck):
        name = source.stem
        ordinary, _ = record(f"ordinary/{name}", [native, "--observe", source])
        unit = out / f"{name}.c"
        unit.write_text(ordinary)
        options = [("error", ["--channel-io-error"])]
        if source == stuck:
            options.append(("denial-error", ["--allocation-fails", "--channel-io-error"]))
            _, message = record(f"reference-park/{name}", [native, "reference", source, "--observe"], expect=1)
            assert "has not returned after 100000 steps" in message
        else:
            required, _ = record(f"required/{name}", [*screen, "emit", "24", source], timeout=120)
            assert required == ordinary
            unit.write_text(required)
            options.append(("normal", []))
        refs = {}
        for label, flags in options:
            stdout, _ = record(f"reference/{name}/{label}", [native, "reference", source, "--observe", *flags])
            refs[label] = json.loads(stdout)
            assert refs[label]["status"] == ("ok" if label == "normal" else "err")
            if label == "normal":
                assert refs[label]["channel"]["received"] == [11, 22]
            if source == stuck:
                assert refs[label]["rows"][0]["word"] == (43 if label == "denial-error" else 23)
        for cc, flags in (("clang-18", ["-O3"]),
                          ("gcc-13", ["-O1", "-g", "-fsanitize=address,undefined",
                                      "-fno-omit-frame-pointer", "-no-pie"])):
            base = [cc, *flags, "-DVIVE_OBSERVE=1", "-std=c11", "-pthread", f"-I{core / 'runtime'}",
                    unit, core / "runtime/runtime.c"]
            binary = out / f"{name}-{cc}"
            record(f"link/{name}/{cc}", [*base, "-o", binary])
            for label, flags in options:
                stdout, _ = record(f"native/{name}/{cc}/{label}", [binary, *flags])
                assert json.loads(stdout) == refs[label]
            if source == stuck:
                record(f"park/{cc}/ordinary", [binary], park=2, expect=-15)
                observed = out / f"sites-{cc}"
                record(f"link-sites/{cc}", [*base, here / "pthread_sites.c", "-Wl,--wrap=pthread_join",
                       "-Wl,--wrap=pthread_cond_wait", "-o", observed])
                _, sites = record(f"park/{cc}/sites", [observed], park=2, expect=-15)
                pairs = {site: int(tid) for site, tid in map(str.split, sites.splitlines())}
                parked = json.loads((out / "commands.json").read_text())[-1]
                assert pairs["join"] == parked["pid"]
                assert pairs["condition"] != pairs["join"] and sorted(pairs.values()) == parked["tids"]
    print(f"{len(expected)} forked programs, {list(expected.values()).count('stranded')} stranded, "
          "six bound controls, four two-thread parks, 12 matching native returns, "
          "and two identical proof-required C outputs")

