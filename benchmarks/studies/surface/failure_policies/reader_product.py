"""Build the physical reader and run its simultaneous read/close failure at O2."""
import argparse
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys


def count_sources(source, provider, observer):
    import tiktoken
    result = {}
    client = source.read_text()
    common = [provider.read_text(), observer.read_text()]
    for codec in ("o200k_base", "cl100k_base"):
        enc = tiktoken.get_encoding(codec)
        result[codec] = {"client": len(enc.encode(client)), "fixture": sum(len(enc.encode(s)) for s in common)}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("variant", choices=("explicit", "scope", "original", "shared"))
    parser.add_argument("--lake", required=True)
    parser.add_argument("--clang", required=True)
    parser.add_argument("--source-tokens", action="store_true")
    args = parser.parse_args()
    tree = args.source.resolve()
    sys.path.insert(0, str(tree))
    controls = importlib.import_module("surface.tests.resources.failure-scope.loops.controls")
    fixture, provider = controls.HERE, controls.BASE / "provider.vive"
    tools = tree / "core/.lake/build/bin"
    rows = []
    for policy, cases in controls.corpus().items():
        case = next(row for row in cases if row["id"] == "read-and-close-errors")
        label = f"{policy}-inline-{case['entry']}"
        dest = args.directory.resolve() / label
        dest.mkdir(parents=True, exist_ok=True)
        program = dest / (label + ".vive")
        if args.variant == "explicit":
            source = fixture / ("manual-" + policy + ".vive")
            command = [tree / "surface/vive", "emit-core-export", source, "--core-library", provider,
                       "--core-query", "compiled", "--lake", args.lake, "--calls", "inline", "--entry",
                       case["entry"], "--output", program]
        else:
            source = dest / ("marked-" + policy + ".surface.vive")
            source.write_text((fixture / "reader.vive.in").read_text().replace("@POLICY@", policy))
            interface = dest / (label + ".interface.json")
            interface.write_bytes(subprocess.check_output([tools / "declarations", provider], cwd=tree / "core"))
            command = [sys.executable, fixture / "emit.py", source, "--provider", provider, "--interface", interface,
                       "--calls", "inline", "--entry", case["entry"], "--output", program]
            if args.variant == "shared":
                command.append("--share-terminals")
        (dest / "surface.stdout").write_bytes(subprocess.check_output(command, cwd=tree))
        c = dest / "generated.c"
        c.write_bytes(subprocess.check_output([tools / "nativeC", "export", program, "surface_export", "vive_loop",
                                               "--trust-foreign-module", provider], cwd=tree / "core"))
        binary = dest / "O2"
        subprocess.run([args.clang, "-std=c11", "-O2", "-I", tree / "core/runtime", c, fixture / "observer.c",
                        "-o", binary], check=True)
        observed = json.loads(subprocess.check_output([binary, *map(str, controls.inputs(case))]))
        if observed != case["expected"]:
            raise ValueError((args.variant, policy, case["id"], observed, case["expected"]))
        (dest / "observation.json").write_text(json.dumps(observed, indent=2) + "\n")
        sections = subprocess.check_output(["size", "-A", "-d", binary], text=True)
        symbols = subprocess.check_output(["nm", "-S", "--size-sort", binary], text=True)
        dynamic = subprocess.check_output(["readelf", "-d", binary], text=True)
        for name, value in (("sections", sections), ("symbols", symbols), ("dynamic", dynamic)):
            (dest / (name + ".txt")).write_text(value)
        text_bytes = int(next(line.split()[1] for line in sections.splitlines() if line.split()[:1] == [".text"]))
        export_bytes = int(next(line.split()[1] for line in symbols.splitlines() if line.split()[-1:] == ["vive_loop"]), 16)
        rows.append(dict(policy=policy, strategy="inline", entry=case["entry"], case=case["id"], observed=observed,
                         product=dict(elf_bytes=binary.stat().st_size, c_bytes=c.stat().st_size, text_bytes=text_bytes,
                                      export_bytes=export_bytes, needed=re.findall(r"\(NEEDED\).*?\[([^]]+)\]", dynamic))))
        if args.source_tokens:
            rows[-1]["source_tokens"] = count_sources(source, provider, fixture / "observer.c")
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
