"""Replay stored results as the independent observer's tag and payload words."""
import argparse
import json
import os
from pathlib import Path
import tempfile

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.owned_wrapper_cases import CORE, native, reference
from . import forwarding_oracle, local_oracle, matching_oracle, oracle

HERE = Path(__file__).resolve().parent
SUITES = dict(returned=oracle, forwarded=forwarding_oracle, matched=matching_oracle, locals=local_oracle)


def rows(name):
    if name == "local_holdouts":
        yield from json.loads((HERE / "local_holdouts.json").read_text())["cases"]
        return
    packet = SUITES[name]
    yield from packet.corpus()
    if name in ("locals", "matched"):
        for row in packet.scalar_corpus():
            yield dict(row, entry="scalar")


def adapter(entry, arity, api="api", target=None):
    names = [f"p{i}" for i in range(arity)]
    params = " ".join(names) + ":word" if names else ""
    args = ", ".join(f"{api}.N({slot})" for slot in names)
    if entry in ("bool_input", "bool_local", "bool_match", "disjoint"):
        args = "Flag(p0) != 0"
    call = f"{api}.{target or entry}({args})?"
    if entry == "scalar":
        return f"pub fn scalar({params}) -> score:word\n  return word({call})\n"
    return f"""pub fn {entry}({params}) -> tag payload:word
  match {call}
    Ok(value) => return 0, word(value)
    Err(error) => return 1, word(error)
"""


def prepare(work, name):
    cases = list(rows(name))
    path = json.dumps(os.path.relpath(HERE / (name + ".vive"), work))
    arities = {row["entry"]: len(row["inputs"]) for row in cases}
    client = work / "client.vive"
    client.write_text(f"import {path} as api\ndomain Flag = 0..=1\n" +
                      "\n".join(adapter(entry, n) for entry, n in arities.items()))
    probes = []
    for i, row in enumerate(cases):
        expected = row["expected"]
        words = [expected["value"]] if "value" in expected else expected.get("words", [])
        reply = dict(native_ok=expected["status"] != "trap", words=words, reference_elements_held=0)
        probes.append((row["entry"], dict(id=str(i), inputs=row["inputs"], expected=reply)))
    return client, probes


def changes(work):
    # Exercise wrong tags, lost copies and reassigned arm payloads as admitted programs.
    returned = (HERE / "returned.vive").read_text()
    local = (HERE / "locals.vive").read_text()
    (work / "returned.vive").write_text(returned)
    edits = [
        ("tagged", returned, "route", 1, [1, 1]),
        ("edited", returned.replace("return Ok(n)\n", "return Ok(n + 1)\n"), "route", 1, [0, 2]),
        ("lost", local.replace("original = Err(2)\n  return saved", "original = Err(2)\n  return original"),
         "copied", 7, [1, 2]),
        ("replaced", local.replace("r = Ok(0)\n      return Ok(value)", "r = Ok(0)\n      return r"),
         "arm_snapshot", 7, [0, 0]),
        ("success", local.replace("if n == 0 return Err(0)", "if n == 0 return Ok(0)"), "route", 0, [0, 0]),
    ]
    imports, functions, probes = [], [], []
    for name, source, target, arg, words in edits:
        (work / (name + ".vive")).write_text(source)
        imports.append(f'import "{name}.vive" as m_{name}')
        fn = adapter(name, 1, "m_" + name, target)
        if name == "tagged":
            fn = fn.replace("return 0, word(value)", "return 1, word(value)")
        functions.append(fn)
        probes.append((name, dict(id=name, inputs=[arg], expected=dict(
            native_ok=True, words=words, reference_elements_held=0))))
    client = work / "changes.vive"
    client.write_text("\n".join(imports + functions))
    return client, probes


def check(name):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        source, probes = changes(work) if name == "changes" else prepare(work, name)
        calls = []
        for entry, row in probes:
            words = row["expected"]["words"]
            value = words[0] if words and entry == "scalar" else words or None
            calls.append(Call(entry, tuple(row["inputs"]), value))
        check_calls(source, calls, CORE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = [*SUITES, "local_holdouts", "changes"]
    parser.add_argument("--suite", choices=modes)
    args = parser.parse_args()
    for name in [args.suite] if args.suite else modes:
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            source, probes = changes(work) if name == "changes" else prepare(work, name)
            reference(work, probes, source)
            print(f"Matched {len(probes)} {name} Reference cases.")
            native(work, probes, source, blank=(123456789, 987654321), scores=("scalar",))


if __name__ == "__main__":
    main()
