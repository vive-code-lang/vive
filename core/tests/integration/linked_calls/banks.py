"""Check private banks, launch refusal, mutual tail calls and owner receipts."""
import json
import os
import shutil

from client import CC, FIXTURES, FLAGS, NATIVE, RUNTIME, VIVE, Programs, reject, replay, run, service


def receipts(result):
    return [(row["next"], row["receipts"]) for row in result["rows"]]


def banks(work):
    programs = Programs(work, CC, (VIVE, "run"))
    runtime = RUNTIME / "runtime.c"
    source = FIXTURES / "banks.vive"
    service(programs, source, [([], "ok", [33, 31])])
    ungranted = work / "ungranted.vive"
    ungranted.write_text(source.read_text().replace("edit mark:word", "mark:word"))
    reject(ungranted, "'mark' requires edit. 'save'")
    first = 1 << 63
    # The two calls produce 42. Only forwarding the reported slot exposes
    # the identity of the callee's temporary.
    private = FIXTURES / "private-move.vive"
    forwarded = work / "forwarded.vive"
    forwarded.write_text(private.read_text().replace("stamp data", "stamp out").replace("  set out data\n", ""))
    for source, bank in [(private, 0), (forwarded, first + 1)]:
        seen, = service(programs, source, [([], "ok", [42])], observe=True)
        assert seen["rows"][0]["bank"] == bank, seen

    # A scalar temporary takes the first private bank. Only denying
    # the next bank should refuse the following call's allocation.
    for name in ("private-denial.vive", "banked-denial.vive"):
        service(programs, FIXTURES / name,
                [(["--deny", str(first), "0"], "ok", [42]),
                 (["--deny", str(first + 1), "0"], "err", [42])], observe=True)

    # A resident adapter also consumes private identities. The next
    # helper moves its local bank to a public row, where compare sees it.
    service(programs, FIXTURES / "private-edit.vive", [([], "ok", [7])], observe=True)

    nested = FIXTURES / "private-banks.vive"
    service(programs, nested, [([], "ok", [13, 13, 13])], observe=True)
    # A refused conditional launch calls stamp directly from fallback.
    # A total fork reserves both arms before executing its serial fallback.
    total = work / "total.vive"
    total.write_text(nested.read_text().replace(
        "parallel nested a b | stamp c -> done done done done fallback\nfallback:\n  call stamp c -> done done",
        "fork nested stamp with a b -> done done"))
    refuse = work / "refuse.h"
    refuse.write_text("#include <pthread.h>\n#define pthread_create(...) 1\n")
    for source, expected in [(nested, [0, 1, first]), (total, [first + 2, first + 3, first + 1])]:
        program = work / "private.c"
        program.write_text(run(NATIVE, "--observe", source))
        run(CC, *FLAGS, "-DVIVE_OBSERVE=1", "-include", refuse, program, runtime, "-o", work / "private")
        rows = json.loads(run(work / "private"))["rows"]
        assert [r["bank"] for r in rows] == expected, rows

    tails = FIXTURES / "tail-banks.vive"
    service(programs, tails, [([], "ok", [None, None, 73])])
    # A compatible mutual tail transfer preserves the saved bank at any depth.
    # Exercise the physical stack without relying on the C optimizer.
    deep = work / "deep.vive"
    deep.write_text(tails.read_text().replace("set count 16", "set count 250000"))
    program = work / "deep.c"
    program.write_text(run(NATIVE, "--observe", deep))
    clang = CC if "clang" in run(CC, "--version").lower() else shutil.which("clang", path=os.defpath)
    run(clang or CC, *FLAGS, *(["-O0"] if clang else []), "-DVIVE_OBSERVE=1", program, runtime, "-o", work / "deep")
    assert json.loads(run(work / "deep"))["rows"][2]["word"] == 73

    aggregate, _ = service(programs, FIXTURES / "aggregate.vive", [
        ([], "ok", [None, None, 4]), (["--deny", "0", "0"], "err", [None, None, 0]),
    ])
    assert receipts(aggregate) == [(1, [0]), (0, []), (0, [])], aggregate
    exchange, = service(programs, FIXTURES / "exchange-owner.vive", [([], "ok", [None, 11])])
    assert receipts(exchange) == [(2, [1, 0]), (0, [])], exchange
    print("Bank identities, tail calls and aggregate ownership passed")


if __name__ == "__main__":
    replay(banks)
