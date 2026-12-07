"""Exercise linked Core procedures, service grants, and callable host ABIs."""
import ctypes
import json
import os
import shutil
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
TOOLS = CORE / ".lake/build/bin"
FIXTURES = Path(__file__).with_suffix("")
ROOT = FIXTURES / "main.vive"


def run(*args):
    result = subprocess.run(args, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f"{args} failed with {result.returncode}\n{result.stderr}")
    return result.stdout


def worker_cuts(path):
    vive = TOOLS / "vive"
    # Names in either partition retain their lexical identity through lowering.
    ordinary = """private proc inc in n:word out?:word ok n out err n
  add out n 1
  return ok
end"""
    probe = """frame Inputs with:word else:word
end
{worker}
private proc keep in v:word ok v err v
  return ok
end
proc probe in tag:word with:word else?:word ok else err -
  {statement}
done: drop tag
  drop with
  return ok
bad: cleanup
  return err
end
"""
    for statement in ("dispatch tag in inc with with else -> done bad",
                      "parallel inc %Inputs | keep -> done bad bad bad bad",
                      "fork keep inc with tag -> done bad"):
        path.write_text(probe.format(worker=ordinary, statement=statement))
        assert json.loads(run(vive, "run", path, "probe", "0", "20")) == {"status": "ok", "result": 21}

    # The native provider also names its own formals with these same markers.
    provider = "private foreign trusted threadsafe nounwind proc inc c increase in with:word else?:word ok with else err with"
    path.write_text(probe.format(worker=provider, statement="parallel inc %Inputs | keep -> done bad bad bad bad"))
    run(vive, "check", path)

    # The backing buffer stays private to a worker that received only a child.
    child = """private proc whole in backing:buffer<word> spare:word ok = err =
  locals value:word
  set value 99
  buffer.exchange backing 1 value ?
  return ok
end
proc visit in child:mutslice<word> index:word ok = err =
  {statement}
done: return ok
end
"""
    for statement in ("call whole ?", "taildispatch index in whole -> done"):
        path.write_text(child.format(statement=statement))
        result = subprocess.run([vive, "check", path], capture_output=True, text=True)
        assert result.returncode and "'whole' expects 2 arguments" in result.stderr, result

    # A grant-only cut supplies zero slots, even when the caller has a live tag.
    grant = """import transaction
proc work in x:word @txn:fresh ok x:word @txn:fresh err x:word @txn:fresh
  return ok
end
proc keep in v:word ok v err v
  return ok
end
proc ask in tag:word @txn:fresh ok tag:word @txn:fresh err tag:word @txn:fresh
  {statement}
done: return ok
bad: return err
end
"""
    for statement in ("dispatch tag in work with @txn:left -> done bad",
                      "parallel work @txn:left | keep tag -> done bad bad bad bad",
                      "fork work keep with @txn:left -> done bad"):
        path.write_text(grant.format(statement=statement))
        result = subprocess.run([vive, "check", path], capture_output=True, text=True)
        assert result.returncode and "'work' expects 1 arguments" in result.stderr, result


def worker_grants(path):
    vive = TOOLS / "vive"
    source = """import channel
import transaction
proc send in @tx @txn:fresh ok @tx @txn:fresh err @tx @txn:fresh
  return ok
end
proc receive in @rx ok @rx err @rx
  return ok
end
proc probe in @tx @rx @txn:fresh ok @tx @rx @txn:fresh err @tx @rx @txn:fresh
  parallel {arms} -> done bad bad bad bad
done: return ok
bad: return err
end
"""
    # Naming one arm's endpoint leaves other grants inferred from the signatures.
    path.write_text(source.format(arms="send | receive @rx"))
    run(vive, "check", path)
    for arms, error in (("send @rx | receive", "parallel grant '@rx' disagrees"),
                        ("send | receive @txn:right", "parallel grant '@txn:right' disagrees"),
                        ("send @tx | receive @tx", "endpoint is named twice")):
        path.write_text(source.format(arms=arms))
        result = subprocess.run([vive, "check", path], capture_output=True, text=True)
        assert result.returncode and error in result.stderr, result


def main():
    vive, native = TOOLS / "vive", TOOLS / "nativeC"
    run(vive, "check-exe", ROOT)
    observed = json.loads(run(vive, "run", ROOT))
    assert observed["status"] == "ok" and [row["word"] for row in observed["rows"]] == [7, 8]
    for name, arg, expected in [("increment", 99, 100), ("run_twice", 99, 198), ("run_twice", 100, None)]:
        result = {"status": "err" if expected is None else "ok", "result": expected}
        assert json.loads(run(vive, "run", ROOT, name, str(arg))) == result
        assert json.loads(run(native, "reference", ROOT, name, str(arg))) == result
    interface = json.loads(run(TOOLS / "declarations", ROOT))
    assert {entry["name"] for entry in interface["procedures"]} == {"main", "bump", "increment", "run_twice", "twice"}

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        worker_cuts(work / "cuts.vive")
        worker_grants(work / "grants.vive")
        cc = os.environ.get("CC", "cc")
        flags = ["-O2", "-std=c11", "-pthread", "-I", CORE / "runtime"]
        runtime = CORE / "runtime/runtime.c"
        def service(source, cases, observe=False, receipts=None):
            run(vive, "check-exe", source)
            program = work / "main.c"
            flags_host = ["--observe"] if observe else []
            program.write_text(run(native, *flags_host, source))
            run(cc, *flags, "-DVIVE_OBSERVE=1", program, runtime, "-o", work / "main")
            for options, status, words in cases:
                reference = json.loads(run(vive, "run", source, *flags_host, *options))
                assert reference["status"] == status and [row["word"] for row in reference["rows"]] == words, reference
                assert json.loads(run(work / "main", *options)) == reference, (source, options, reference)
                if receipts is not None and status == "ok":
                    assert [(r["next"], r["receipts"]) for r in reference["rows"]] == receipts, reference
                if "channel" in reference:
                    sent = [8] if status == "ok" else []
                    assert reference["channel"]["sent"] == sent and reference["channel"]["received"] == sent

        service(ROOT, [([], "ok", [7, 8])])
        scalar = CORE / "spec/examples/system-shared-call-target.vive"
        assert json.loads(run(vive, "run", scalar)) == {"status": "ok", "result": 27}
        service(scalar, [([], "ok", [27])], observe=True)
        service(FIXTURES / "banks.vive", [([], "ok", [33, 31])])
        service(CORE / "spec/examples/storage-scalar-slice-append.vive", [([], "ok", [1742])], observe=True)
        first = 1 << 63
        # A scalar temporary takes the first private bank. Only denying
        # the next bank should refuse the following call's allocation.
        service(FIXTURES / "private-denial.vive",
                [(["--deny", str(first), "0"], "ok", [42]),
                 (["--deny", str(first + 1), "0"], "err", [42])], observe=True)
        nested = FIXTURES / "private-banks.vive"
        service(nested, [([], "ok", [13, 13, 13])], observe=True)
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
            program.write_text(run(native, "--observe", source))
            run(cc, *flags, "-DVIVE_OBSERVE=1", "-include", refuse, program, runtime, "-o", work / "private")
            rows = json.loads(run(work / "private"))["rows"]
            assert [r["bank"] for r in rows] == expected, rows
        tails = FIXTURES / "tail-banks.vive"
        service(tails, [([], "ok", [None, None, 73])])
        # A compatible mutual tail transfer preserves the saved bank at any depth.
        # Exercise the physical stack without relying on the C optimizer.
        deep = work / "deep.vive"
        deep.write_text(tails.read_text().replace("set count 16", "set count 250000"))
        program = work / "deep.c"
        program.write_text(run(native, "--observe", deep))
        clang = cc if "clang" in run(cc, "--version").lower() else shutil.which("clang", path=os.defpath)
        run(clang or cc, *flags, *(["-O0"] if clang else []), "-DVIVE_OBSERVE=1", program, runtime, "-o", work / "deep")
        assert json.loads(run(work / "deep"))["rows"][2]["word"] == 73
        service(FIXTURES / "aggregate.vive",
                [([], "ok", [None, None, 4]), (["--deny", "0", "0"], "err", [None, None, 0])],
                receipts=[(1, [0]), (0, []), (0, [])])
        service(FIXTURES / "exchange-owner.vive", [([], "ok", [None, 11])], receipts=[(2, [1, 0]), (0, [])])
        exchanges = [([], "ok", [8]), (["--channel-io-error"], "err", [0]), (["--allocation-fails"], "err", [0])]
        service(FIXTURES / "service.vive", exchanges)
        (work / "workers.vive").write_text((FIXTURES / "workers.vive").read_text())
        fork = (FIXTURES / "service.vive").read_text().replace(
            "parallel produce packet | consume result -> done refused refused refused unstarted",
            "fork produce consume with packet @tx -> done refused",
        ).split("unstarted:")[0] + "end\n"
        (work / "fork.vive").write_text(fork)
        service(work / "fork.vive", exchanges)

        units = work / "exports"
        run(native, "export-many", ROOT, units, "bump", "vive_bump", "run_twice", "vive_twice")
        saved = FIXTURES / "saved-result.vive"
        run(native, "export-many", saved, units, "saved_result", "vive_saved_result")
        lib = work / "calls.so"
        run(cc, *flags, "-fPIC", "-shared", *sorted(units.glob("*.c")), runtime, "-o", lib)
        api = ctypes.CDLL(str(lib))
        word = ctypes.c_uint64
        api.vive_twice.argtypes = [word, ctypes.POINTER(word)]
        api.vive_twice.restype = ctypes.c_bool
        api.vive_bump.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
        api.vive_bump.restype = ctypes.c_bool
        out = word(0)
        assert api.vive_twice(99, ctypes.byref(out)) and out.value == 198
        assert not api.vive_twice(100, ctypes.byref(out)) and out.value == 198
        api.vive_saved_result.argtypes = [word, word, ctypes.POINTER(word)]
        api.vive_saved_result.restype = ctypes.c_bool
        for divisor, direct, expected in [(2, 0, None), (0, 0, 73), (2, 1, 73), (0, 1, 73)]:
            assert json.loads(run(vive, "run", saved, "saved_result", str(divisor), str(direct)))["result"] == expected
            previous = out.value
            assert api.vive_saved_result(divisor, direct, ctypes.byref(out)) == (expected is not None)
            assert out.value == (previous if expected is None else expected)
        backing = (word * 2)(41, 99)
        assert api.vive_bump(backing, 2, ctypes.byref(out)) and out.value == 42
        assert tuple(backing) == (41, 99)
        assert not api.vive_bump(None, 0, ctypes.byref(out)) and out.value == 42

        (work / "main.vive").write_text(ROOT.read_text())
        leaves = (FIXTURES / "words.vive").read_text()
        byte_leaf = (
            "proc increment in input:bytes out?:word ok = out err =\n"
            "  bytes.len out input\n  return ok\nend\n"
        )
        def reject(path, reason):
            result = subprocess.run([vive, "check", path], capture_output=True, text=True)
            assert result.returncode == 1 and reason in result.stderr, result.stderr

        for source, reason in [
            (leaves.replace("proc increment", "private proc increment"), "increment"),
            (leaves.replace(leaves[:leaves.index("proc twice")], byte_leaf), "bytes"),
        ]:
            (work / "words.vive").write_text(source)
            run(vive, "check", work / "words.vive")
            reject(work / "main.vive", reason)

        mutated = leaves.replace("add out input 1", "add input input 1\n  add out input 1")
        (work / "words.vive").write_text(mutated)
        service(work / "main.vive", [([], "ok", [7, 9])])
        (work / "workers.vive").write_text((FIXTURES / "workers.vive").read_text().replace(
            "result:word @rx ok result", "result:word ok result",
        ))
        reject(work / "fork.vive", "protocol state")

        # An import in a sibling file cannot change an unannotated frame's vocabulary.
        (work / "words.vive").write_text(leaves)
        (work / "choice.vive").write_text(
            "proc choice in - ok = err =\n  branch yes no\nyes:\n  return ok\nno:\n  return err\nend\n"
        )
        (work / "main.vive").write_text("import choice.vive\n" + ROOT.read_text())
        run(vive, "check", work / "main.vive")
        (work / "main.vive").write_text(ROOT.read_text() + (work / "choice.vive").read_text())
        run(vive, "check", work / "main.vive")
        (work / "main.vive").write_text("import choice.vive\n" + ROOT.read_text())
        (work / "choice.vive").write_text("import nonexistent\n")
        bad_import = subprocess.run([vive, "check", work / "main.vive"], capture_output=True, text=True)
        assert bad_import.returncode == 1 and "nonexistent" in bad_import.stderr, bad_import.stderr
    print("Linked calls, private copies, bank state and FIFO workers matched the reference and native ABIs.")


if __name__ == "__main__":
    main()
