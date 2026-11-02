"""Issue and execute the original two terminal-drop policies in one historical source tree."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys


def selected(cases, complete):
    if complete:
        return cases
    outcomes = {}
    for case in cases:
        expected = case["expected"]
        outcomes.setdefault((expected["kind"], expected["payload"]), case)
    return list(outcomes.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("edition", choices=("before", "after"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("--clang", required=True)
    parser.add_argument("--original", action="store_true")
    args = parser.parse_args()
    tree, out = args.tree.resolve(), args.directory.resolve()
    sys.path.insert(0, str(tree))
    historical = importlib.import_module("surface.tests.resources.failure-scope.check")
    core = tree / "core"
    tools = core / ".lake/build/bin"
    policies, forms = historical.corpus()
    providers = out / "native-providers/original"
    clients = out / "clients"
    providers.mkdir(parents=True, exist_ok=True)
    clients.mkdir(parents=True, exist_ok=True)
    provider = providers / "provider.vive"
    provider.write_text(historical.moved_imports((historical.BASE / "provider.vive").read_text(),
                                                historical.BASE, providers))
    interface = provider.with_suffix(".json")
    interface.write_bytes(subprocess.check_output([tools / "declarations", provider], cwd=core))
    rows = {}
    for policy in ("replacement", "preservation"):
        name = "explicit-" + policy
        form = forms[name]
        client = clients / (name + ".vive")
        client.write_text(form["source"])
        directory = out / "native" / (name + "-inline-original")
        directory.mkdir(parents=True, exist_ok=True)
        emitted = directory / "emitted.vive"
        argv = [sys.executable, tree / "surface/tests/temporary-words/emit.py", client, "--entry", "run",
                "--provider", provider, "--interface", interface, "--calls", "inline", "--output", emitted]
        if args.edition == "after":
            argv.append("--omit-scratch-drops")
        frontend = json.loads(subprocess.check_output(argv, cwd=tree))
        (directory / "surface.json").write_text(json.dumps(frontend, indent=2) + "\n")
        c = directory / "generated.c"
        c.write_bytes(subprocess.check_output([tools / "nativeC", "export", emitted, "surface_export",
                                               "vive_observe", "--trust-foreign-module",
                                               historical.native.PEER / "handles.vive",
                                               "--trust-foreign-module", provider], cwd=core))
        binary = directory / "O2"
        subprocess.run([args.clang, "-std=c11", *historical.native.MODES["O2"], "-I", core / "runtime",
                        "-I", historical.native.PEER, "-I", directory, historical.BASE / "host.c",
                        historical.BASE / "provider.c", "-o", binary], check=True)
        corpus = [case for case in policies[form["policy"]] if case.get("provider_variant") != historical.BAD]
        cases = selected(corpus, args.original)
        input_rows = [[*case["input"], historical.native.VARIANTS[case.get("provider_variant", "original")]]
                      for case in cases]
        wire = "".join(" ".join(map(str, row)) + "\n" for row in input_rows)
        (directory / "inputs.tsv").write_text(wire)
        output = subprocess.check_output([binary], input=wire, text=True)
        observations = [historical.native.decode(line) for line in output.splitlines()]
        expected = [case["expected"] for case in cases]
        if observations != expected:
            raise ValueError((args.edition, policy, observations, expected))
        (directory / "observations.json").write_text(json.dumps(observations, indent=2) + "\n")
        sizes = subprocess.check_output(["size", "-A", binary], text=True)
        (directory / "size.txt").write_text(sizes)
        native_text = directory / "O2.text"
        subprocess.run(["objcopy", "-j", ".text", "-O", "binary", binary, native_text], check=True)
        rows[policy] = dict(core_bytes=emitted.stat().st_size, c_bytes=c.stat().st_size,
                            file_bytes=binary.stat().st_size, text_bytes=native_text.stat().st_size,
                            cases=[case["id"] for case in cases], original_cases=len(corpus),
                            observations=observations, temporary_outputs=frontend["temporary_outputs"],
                            omit_scratch_drops=frontend.get("omit_scratch_drops", False))
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
