"""Issue and observe scoped O2 policy products using one original Surface and Core source tree."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tree", type=Path)
    p.add_argument("directory", type=Path)
    p.add_argument("--mode", required=True, choices=("scope", "normal", "temporary"))
    p.add_argument("--clang", required=True)
    p.add_argument("--lake", required=True)
    p.add_argument("--original", action="store_true")
    args = p.parse_args()
    tree, out = args.tree.resolve(), args.directory.resolve()
    sys.path.insert(0, str(tree))
    historical = importlib.import_module("surface.tests.resources.failure-scope.check")
    core = tree / "core"
    tools = core / ".lake/build/bin"
    policies, forms = historical.corpus()
    provider_dir, clients = out / "native-providers/original", out / "clients"
    provider_dir.mkdir(parents=True, exist_ok=True)
    clients.mkdir(parents=True, exist_ok=True)
    provider = provider_dir / "provider.vive"
    provider.write_text(historical.moved_imports((historical.BASE / "provider.vive").read_text(),
                                                historical.BASE, provider_dir))
    interface = provider.with_suffix(".json")
    interface.write_bytes(subprocess.check_output([tools / "declarations", provider], cwd=core))
    treatments = [(s, strategy) for s in ("explicit-replacement", "explicit-preservation")
                  for strategy in (("inline", "shared") if args.original else ("inline",))]
    if args.mode != "scope":
        treatments.extend((name, "core") for name in ("manual-replace", "manual-keep"))
    rows = []
    for subject, strategy in treatments:
        manual = strategy == "core"
        policy = subject.removeprefix("manual-") if manual else forms[subject]["policy"]
        base = historical.BASE / "control.vive" if policy == "replace" else historical.HERE / "control-keep.vive"
        directory = out / "native" / (subject + "-" + strategy + "-original")
        directory.mkdir(parents=True, exist_ok=True)
        emitted = directory / ("control.vive" if manual else "emitted.vive")
        entry = "observe" if manual else "surface_export"
        if manual:
            emitted.write_text(base.read_text().replace("import provider.vive", "import " + os.path.relpath(provider, directory)))
        else:
            client = clients / (subject + ".vive")
            client.write_text(forms[subject]["source"])
            if args.mode == "normal":
                argv = [tree / "surface/vive", "emit-core-export", client, "--entry", "run", "--core-library", provider,
                        "--core-query", "compiled", "--lake", args.lake, "--calls", strategy, "--output", emitted]
            else:
                script = (tree / "surface/tests/temporary-words/emit.py" if args.mode == "temporary"
                          else historical.HERE / "emit.py")
                argv = [sys.executable, script, client, "--provider", provider, "--interface", interface,
                        "--calls", strategy, "--output", emitted]
                if args.mode == "temporary":
                    argv += ["--entry", "run"]
            (directory / "surface.stdout").write_bytes(subprocess.check_output(argv, cwd=tree))
        c = directory / "generated.c"
        c.write_bytes(subprocess.check_output([tools / "nativeC", "export", emitted, entry, "vive_observe",
                                               "--trust-foreign-module", historical.native.PEER / "handles.vive",
                                               "--trust-foreign-module", provider], cwd=core))
        binary = directory / "O2"
        subprocess.run([args.clang, "-std=c11", *historical.native.MODES["O2"], "-I", core / "runtime",
                        "-I", historical.native.PEER, "-I", directory, historical.BASE / "host.c",
                        historical.BASE / "provider.c", "-o", binary], check=True)
        corpus = [v for v in policies[policy] if v.get("provider_variant") != historical.BAD]
        distinct = {}
        for case in corpus:
            expected = case["expected"]
            distinct.setdefault((expected["kind"], expected["payload"]), case)
        cases = corpus if args.original else list(distinct.values())
        inputs = [[*v["input"], historical.native.VARIANTS[v.get("provider_variant", "original")]] for v in cases]
        wire = "".join(" ".join(map(str, v)) + "\n" for v in inputs)
        observations = [historical.native.decode(line) for line in subprocess.check_output([binary], input=wire,
                        text=True).splitlines()]
        if observations != [v["expected"] for v in cases]:
            raise ValueError((subject, strategy, "native policy histories differ"))
        (directory / "observations.json").write_text(json.dumps(observations, indent=2) + "\n")
        size = subprocess.check_output(["size", "-A", binary], text=True)
        (directory / "size.txt").write_text(size)
        native_text = int(next(line.split()[1] for line in size.splitlines() if line.split() and line.split()[0] == ".text"))
        symbol = next(line for line in subprocess.check_output(["nm", "-S", binary], text=True).splitlines()
                      if line.endswith(" T vive_observe"))
        row = dict(subject=subject, strategy=strategy, core_lines=len(emitted.read_text().splitlines()),
                   generated_c_bytes=c.stat().st_size, fixture_elf_bytes=binary.stat().st_size,
                   fixture_text_bytes=native_text, entry_symbol=symbol, entry_bytes=int(symbol.split()[1], 16),
                   cases=[v["id"] for v in cases], original_cases=len(corpus))
        if args.mode == "scope":
            from surface.compiler.core_calls import CoreLibrary
            from surface.compiler.failure_scopes import probe
            measure = importlib.import_module("surface.tests.resources.failure-scope.measure")
            import tiktoken
            source = forms[subject]["source"]
            row["scope_expansion"] = probe(source, CoreLibrary(provider, json.loads(interface.read_text()))).failure_scope_report
            row["canonical_tokens"] = {}
            for codec in ("o200k_base", "cl100k_base"):
                enc = tiktoken.get_encoding(codec)
                row["canonical_tokens"][codec] = {
                    "surface": len(enc.encode(measure.canonical(source), disallowed_special=())),
                    "core": len(enc.encode(measure.canonical(base.read_text()), disallowed_special=()))}
        rows.append(row)
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
