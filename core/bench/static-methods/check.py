"""Exercise inferred static calls in the declarations, reference and Clang entry points."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
WORD = ctypes.c_uint64
MAX_WORD = 2**64 - 1

CASES = {
    ("pick", "score"): [((0,), 42), ((1,), 7), ((2,), None)],
    ("finite-receiver", "finite_score"): [((), 42)],
    ("order", "scan_ascending"): [
        ((3, 1, 2, 3, 0, 77), 1), ((3, 1, 2, 3, 3, 77), 0),
        ((3, 1, 2, 3, 0, 2), None), ((4, 1, 2, 3, 0, 77), None)],
    ("order", "scan_descending"): [
        ((3, 1, 2, 3, 0, 77), 0), ((3, 1, 2, 3, 3, 77), 1),
        ((0, 5, 5, 5, 0, 5), 1)],
    ("table", "calc"): [((0,), 1), ((3,), 4), ((4,), 5), ((MAX_WORD,), 0)],
    ("ordering", "compare_pair"): [
        ((1, 9, 2, 3), 0), ((1, 9, 1, 9), 1), ((1, 9, 1, 3), 2)],
    ("ordering", "constant_order"): [((0,), 0), ((1,), 1), ((2,), 2)],
    ("effects", "worker_sum"): [((0, 35), 42), ((1, MAX_WORD), 6)],
    ("effects", "held_value"): [((0, 41), 48), ((1, 64), 71)],
    ("default_client", "word_score_entry"): [((0, 9), None), ((7, 9), 14), ((MAX_WORD, 0), MAX_WORD)],
    ("default_client", "stamp_score_entry"): [((0, 9), 9), ((7, 9), 9), ((0, MAX_WORD), MAX_WORD)],
    ("nested-disposal", "boxed"): [((0,), 0), ((37,), 37), ((MAX_WORD,), MAX_WORD)],
    ("nested-disposal", "phantom"): [((0,), 0), ((37,), 0), ((MAX_WORD,), 0)],
    ("receiver", "settled_ticket"): [((0,), 0), ((42,), 42), ((MAX_WORD,), MAX_WORD)],
    ("duties", "ticket_id"): [((0,), 0), ((31,), 31), ((MAX_WORD,), MAX_WORD)],
    ("scalar", "scalar_word"): [((0,), None), ((63,), 100), ((MAX_WORD,), MAX_WORD ^ 91)],
    ("scalar", "scalar_other"): [((0,), 0), ((63,), 63), ((MAX_WORD,), MAX_WORD)],
    ("resident", "resident_word"): [((1, 0, 0), 13111), ((1, 0, 1), 3111),
                                     ((1, 1, 0), 2211), ((0, 0, 0), 12220)],
    ("resident", "resident_other"): [((1, 0, 0), 12212), ((1, 0, 1), 2212),
                                      ((0, 0, 0), 2211), ((2, 1, 0), 12311)],
}


def run(*args):
    return subprocess.check_output(args, text=True)


def refused(tools, path, diagnostic):
    result = subprocess.run([tools / "vive", "check", path], text=True, capture_output=True)
    assert result.returncode == 1 and diagnostic in result.stderr, result.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    tools = parser.parse_args().bin_dir
    os.environ["VIVE_STDLIB"] = str(CORE / "std")
    declarations = json.loads(run(tools / "declarations", HERE / "order.vive"))
    visible = {p["name"]: p for p in declarations["procedures"]}
    assert "rank" not in visible
    assert "methodReceiverBindings" not in visible["compare_by"]
    assert [(policy["name"], element["kind"]) for policy, element in
            visible["compare_by"]["methodBindings"]] == [("Ascending", "word"), ("Descending", "word")]
    library = json.loads(run(tools / "declarations", HERE / "default_client.vive"))
    assert "methodBindings" not in next(p for p in library["procedures"] if p["name"] == "score")
    refused(tools, HERE / "unbounded-receiver.vive", ":7: unbounded type specialization: step.V grows through step.V")
    receiver = json.loads(run(tools / "declarations", HERE / "receiver.vive"))
    projected = {p["name"]: p for p in receiver["procedures"]}
    assert not {"discard", "settle"} & projected.keys()
    finish = projected["finish"]
    assert finish["methodReceiverBindings"] == [
        {"receiver": {"kind": "nominal", "name": "Policy", "arguments": []}, "keyParams": [], "orderParams": []}]
    assert finish["methodBindings"][0][1]["name"] == "Ticket"
    effects_api = json.loads(run(tools / "declarations", HERE / "effects.vive"))
    holders = {p["name"]: p for p in effects_api["procedures"]}
    for name, duties in json.loads((HERE / "conditional-duties.json").read_text()).items():
        assert sorted(holders[name]["requirements"], key=lambda r: r["kind"]) == duties
    resident = json.loads(run(tools / "declarations", HERE / "resident.vive"))
    choose = next(p for p in resident["procedures"] if p["name"] == "choose")
    assert "methodBindings" not in choose and choose["formals"][0]["ty"]["kind"] == "mutslice"

    with TemporaryDirectory() as directory:
        temp = Path(directory).resolve()
        sources = []
        for module, proc in CASES:
            source = temp / (proc + ".c")
            source.write_text(run(tools / "nativeC", "export", HERE / (module + ".vive"), proc, "vive_" + proc))
            sources.append(source)
        library = temp / "methods.so"
        subprocess.run([os.environ.get("CLANG", "clang"), "-O3", "-shared", "-fPIC", "-pthread",
                        "-std=c11", "-I", CORE / "runtime", *sources, "-o", library], check=True)
        dll = ctypes.CDLL(str(library))
        for (module, proc), cases in CASES.items():
            f = getattr(dll, "vive_" + proc)
            f.argtypes = [WORD] * len(cases[0][0]) + [ctypes.POINTER(WORD)]
            f.restype = ctypes.c_bool
            for inputs, want in cases:
                observed = json.loads(run(tools / "nativeC", "reference", HERE / (module + ".vive"),
                                          proc, *map(str, inputs)))
                assert observed == {"status": "ok" if want is not None else "err", "result": want}
                out = WORD(0xFEED)
                assert f(*inputs, ctypes.byref(out)) == (want is not None)
                assert out.value == (0xFEED if want is None else want)

        for proc in ("scalar_word", "scalar_other"):
            source = temp / (proc + ".rs")
            checks = []
            for (value,), expected in CASES[("scalar", proc)]:
                result = "None" if expected is None else f"Some({expected})"
                checks.append(f"assert_eq!(evaluate({value}), {result});")
            source.write_text(run(CORE / "tools/rust_host.py", "export", HERE / "scalar.vive", proc)
                              + "\nfn main() {\n" + "\n".join(checks) + "\n}\n")
            binary = temp / proc
            run(CORE / "tools/rust_host.py", "rustc", "-O", source, "-o", binary)
            run(binary)

        effects = (HERE / "effects.vive").read_text()
        callbacks = (HERE / "callbacks.vive").read_text()
        fallback = callbacks.replace("method digest", "proc digest").replace(
            "\n\nproc fast", "\n  set out 7\n  return ok\nend\n\nproc fast", 1
        ).replace("bind digest<Fast> fast\n", "")
        source = temp / "refusal.vive"
        picker = (HERE / "picker.vive").read_text().replace("item?:&T@rows", "item?:&T@order")
        (temp / "picker.vive").write_text(picker)
        source.write_text((HERE / "pick.vive").read_text())
        refused(tools, source, "loan from slot 2, expected a loan from slot 1")

        for policies in (callbacks, fallback):
            (temp / "callbacks.vive").write_text(policies)
            source.write_text(effects)
            run(tools / "vive", "check", source)
            for before, after, diagnostic in [
                ("ticket:Ticket policy:ref<Fast>", "ticket:Ticket policy:ref<Risk>", "has no implicit disposer"),
                ("selected:Fast loan:ref<Fast>", "selected:Risk loan:ref<Risk>", "has no implicit disposer"),
                ("p:Fast borrow:ref<Fast>", "p:Risk borrow:ref<Risk>", "parallel worker 'worker' can fault"),
            ]:
                source.write_text(effects.replace(before, after))
                refused(tools, source, diagnostic)

        # A non-faulting selection only discharges cleanup at that call site.
        explicit_drop = effects + """
pub proc dispose_after<P,T> in item:T policy:ref<P> out?:word ok policy out err policy
  call forwarded policy out else refused
  drop item
  return ok
refused:
  drop item
  return err
end
"""
        source.write_text(explicit_drop)
        drop = next(p for p in json.loads(run(tools / "declarations", source))["procedures"]
                    if p["name"] == "dispose_after")
        assert [r for r in drop["requirements"] if r["kind"] == "dispose"] == [
            {"kind": "dispose", "type": {"kind": "parameter", "name": "T"}}]
        source.write_text(explicit_drop + """
proc consume_ticket in item:Ticket policy:ref<Fast> out?:word ok policy out err policy
  call dispose_after item policy out ?
  return ok
end
""")
        refused(tools, source, "has no implicit disposer")

        receiver = (HERE / "receiver.vive").read_text()
        source.write_text(receiver.replace("bind finish<Policy,Ticket> settle", ""))
        refused(tools, source, "has no implicit disposer")

        for binding, diagnostic in (
            ("finish<Unknown,_> discard", "unknown record 'Unknown'"),
            ("finish<_,Ticket> discard", "concrete policy followed by open type arguments"),
            ("finish<Policy,_> missing", "unknown procedure 'missing'"),
        ):
            source.write_text(receiver.replace("finish<Policy,_> discard", binding))
            refused(tools, source, diagnostic)

        implicit = receiver.replace("  drop item", "  locals pending:U\n  move item pending")
        source.write_text(implicit)
        run(tools / "vive", "check-exe", source)
        source.write_text(implicit.replace("bind finish<Policy,Ticket> settle", ""))
        refused(tools, source, "'Ticket' requires explicit transfer or disposal")
        duties = (HERE / "duties.vive").read_text()
        for binding, diagnostic in [("bind finish<Ticket> settle", "has no implicit disposer"),
                                    ("bind visit<Ticket> local_visit", "is not mobile")]:
            source.write_text(duties.replace(binding, ""))
            refused(tools, source, diagnostic)

        nested = (HERE / "nested-disposal.vive").read_text()
        source.write_text(nested.replace("bind finish<Box<Ticket>> close_box", ""))
        refused(tools, source, "has no implicit disposer")
        source.write_text(nested.replace("unpack item ticket\n  unpack ticket n", "drop item\n  set n 0"))
        refused(tools, source, "has no implicit disposer")

        ordinary = (HERE / "default.vive").read_text()
        # A mutable word formal is legal, but only an implementation that keeps
        # it read-only can receive a literal through a generic helper.
        mutable = ordinary.replace("  xor out value salt", "  set salt 13\n  xor out value salt")
        literal = ("proc constant in key:ref<Stamp> out?:word ok = out err =\n"
                   "  call via key 17 out ?\n  return ok\nend\n")
        source.write_text(mutable + "\nrecord Stamp rank:word\n" + literal)
        run(tools / "vive", "check", source)
        for header in ("constant in key:ref<word>", "constant<T:ord> in key:ref<T>"):
            source.write_text(mutable + "\n" + literal.replace("constant in key:ref<Stamp>", header))
            refused(tools, source, "may write back")
        for program, diagnostic in [
            (ordinary + "\nbind score<word> word_score\n", "duplicate binding"),
            (ordinary.replace("key:ref<word> salt:word", "key:ref<word> val salt:word"), "does not match"),
            (ordinary.replace("key:ref<word> salt:word out?:word ok = out err =",
                              "key:ref<word> salt:word out?:word ok = out err = out"), "does not match"),
        ]:
            source.write_text(program)
            refused(tools, source, diagnostic)
        library = temp / "owner.vive"
        library.write_text(ordinary)
        source.write_text('import "owner.vive" (score)\nbind score<word> outside\n')
        refused(tools, source, "only the defining module")
        outside = temp / "implementation.vive"
        outside.write_text("pub proc external in key:ref<word> salt:word out?:word ok = out err =\n"
                           "  set out salt\n  return ok\nend\n")
        source.write_text('import "implementation.vive" (external)\n'
                          + ordinary.replace("score<word> word_score", "score<word> external"))
        refused(tools, source, "must be defined in its module")
        loan = ("proc pick<T> in left:ref<T> right:ref<T> view?:ref<T>@left ok = view err =\n"
                "  return err\nend\nproc first in a:ref<word> b:ref<word> view?:ref<word>@a ok = view err =\n"
                "  return err\nend\nbind pick<word> first\n")
        source.write_text(loan)
        run(tools / "vive", "check", source)
        source.write_text(loan.replace("ref<word>@a", "ref<word>@b"))
        refused(tools, source, "does not match")
        source.write_text(ordinary + "\nrecord Free\nmethod required<P> in x:ref<P> ok = err =\n"
                          "proc missing in x:ref<Free> ok = err =\n  call required x ?\n  return ok\nend\n")
        refused(tools, source, "no implementation for 'required<Free>'")
        refused(tools, CORE / "spec/examples/static-missing-policy.vive",
                ":4: no implementation for 'mix<Unbound>' in 'helper<Unbound>'")
        pair = (CORE / "bench/slice-chunks/mutable/pair-binding.vive").read_text()
        source.write_text(pair.replace("bind visit_siblings<ExchangeState,word> firsts", ""))
        refused(tools, source, "no implementation for 'visit_siblings<ExchangeState,word>'")
        source = temp / "outside.vive"
        source.write_text("import std.ordering (Ordering)\nproc fabricate in tag:word out?:Ordering ok out err tag\n"
                          "  pack out tag\n  return ok\nend\n")
        result = subprocess.run([tools / "vive", "check", source], text=True, capture_output=True)
        assert result.returncode == 1 and "private to its module" in result.stderr, result.stderr
    print("Static sorting, table evaluation, worker selection and resource custody passed.")


if __name__ == "__main__":
    main()
