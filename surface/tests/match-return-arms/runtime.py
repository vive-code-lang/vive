"""Check selected return arms, refusal and cleanup against independent histories."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"
RETURNED = HERE.parent / "returned-match"
ACTOR = HERE.parent / "resources/buffered-writer/uncertainty"
OWNERS = HERE.parent / "modules/incoming-owning-sums/EXPECTATIONS.json"


def scripted_writer(actions, invalid_payload=False, core_refusal=False):
    # Replace only the foreign leaves. The Reference run sees the
    # scripted replies. The native actor also observes actual file effects.
    flush = actions["flush_outcome"]
    tag = {"Cleaned": 0, "DirtyLeft": 1, "NoReceipt": 2}[flush["arm"]]
    code = 64 if invalid_payload else flush.get("code", 0)
    replies = {"bw_open": "return 17, 0", "bw_queue": "return 0", "bw_flush_outcome": f"return {tag}, {code}"}
    if core_refusal:
        replies["bw_flush_outcome"] = "fail"
    for name, symbol in (("close", "bw_close"), ("discard", "bw_discard"), ("release", "bw_release_unknown"),
                         ("retry", "bw_retry_known"), ("resolve", "bw_resolve")):
        terminal = actions.get(name, {"err": 63})
        replies[symbol] = f"return {terminal['ok']}" if "ok" in terminal else f"fail {terminal['err']}"
    for line in (HERE / "writer.vive").read_text().splitlines():
        if line.startswith("extern c "):
            head, symbol = line.removeprefix("extern c ").split(" = ")
            yield head
            yield "  " + replies[symbol]
        else:
            yield line


def run(*args):
    env = dict(os.environ, VIVE_LIBRARY_ROOT=str(CORE.parent))
    return subprocess.check_output(list(map(str, args)), cwd=CORE, env=env, text=True)


def replay(args, report):
    out = args.output.resolve()

    def reference(source, cases, owner=False):
        label = (HERE if owner else source.parent).name + "/" + source.name
        tape = out / "inputs.json"
        tape.write_text(json.dumps([
            dict(id=r["id"], procedure="surface_export" if owner else r["entry"],
                 inputs=[dict(kind="word", value=i) for i in r["inputs"]]) for r in cases]))
        reader = HERE.parent / "host-ordering/HostReference.lean"
        observations = json.loads(run(args.lake, "env", "lean", "--run", reader, source, tape))
        for case, obs in zip(cases, observations, strict=True):
            report["reference"].append(dict(source=label, observed=obs))
            expected = case["expected_reference" if owner else "expected"]
            assert obs["id"] == case["id"] and obs["fault"] is None, obs
            assert {k: obs[k] for k in expected} == expected, (obs, expected)

    def native(source, entry, cases, owner=False):
        label = source.parent.name + "/" + source.name
        generated = out / "program.c"
        if owner:
            exports = ["vive_writer_run", "--trust-foreign-module", HERE / "writer.vive"]
            client = ["-D_POSIX_C_SOURCE=200809L", "-include", ACTOR / "writer_actor.h",
                      ACTOR / "writer_actor.c", ACTOR / "host.c"]
        else:
            exports = ["vive_arithmetic_run"]
            client = [f"-DVIVE_ARITHMETIC_ARITY={len(cases[0]['inputs'])}", RETURNED / "host.c"]
        generated.write_text(run(args.tools / "nativeC", "export", source, entry, *exports))
        for flags in ("-O0", "-O2"):
            binary = out / "client"
            run(args.cc, "-std=c11", flags, "-I", CORE / "runtime", generated, *client, "-o", binary)
            for case in cases:
                if owner:
                    inputs = [case["actor_scenario"], *case["inputs"]]
                    expected = case["expected_native"]
                else:
                    inputs = case["inputs"]
                    ok, words = case["expected"]["ok"], case["expected"]["words"]
                    expected = dict(ok=ok, words=words, raw_words=words if ok else [case["native_sentinel"]])
                obs = json.loads(run(binary, *inputs))
                report["native"].append(dict(source=label, flags=flags, id=case["id"], observed=obs))
                assert obs == expected, (case["id"], flags, obs, expected)

    for directory in (HERE, RETURNED):
        cases = json.loads((directory / "CASES.json").read_text())["rows"]
        for name in ("candidate", "control"):
            source = directory / (name + ".vive")
            reference(source, cases)
            for entry in sorted({row["entry"] for row in cases}):
                native(source, entry, [row for row in cases if row["entry"] == entry])

    cases = json.loads(OWNERS.read_text())["rows"]
    client = HERE / "owning-candidate.vive"
    native(client, "surface_export", cases, owner=True)
    source = out / client.name
    source.write_text(client.read_text())
    for row in cases:
        scripted = scripted_writer(row["actions"], **row["model_flags"])
        (out / "writer.vive").write_text("\n".join(scripted) + "\n")
        reference(source, [row], owner=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--tools", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    args.tools = args.tools.resolve()
    args.output.mkdir(parents=True)
    report = dict(revision=run("git", "rev-parse", "HEAD").strip(), passed=False,
                  compiler=run(args.cc, "--version").splitlines()[0], reference=[], native=[])
    try:
        replay(args, report)
        report["passed"] = True
        print(f"Passed {len(report['reference'])} Reference and {len(report['native'])} native observations.")
    finally:
        (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
