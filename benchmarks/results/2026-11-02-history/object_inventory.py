#!/usr/bin/env python3
"""Compare the compiled Vive arms of a stock benchmark build on ELF or Mach-O."""
import argparse
from collections import Counter
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import shutil
import subprocess


@dataclass
class Section:
    size: int
    address: int
    kind: str
    zero_fill: bool
    contents: bytearray = field(default_factory=bytearray)
    relocations: list[str] = field(default_factory=list)


@dataclass
class Object:
    format: str
    sections: dict[str, Section] = field(default_factory=dict)
    symbols: dict[str, tuple] = field(default_factory=dict)
    exports: set[str] = field(default_factory=set)
    imports: set[str] = field(default_factory=set)

    def contents(self, kind):
        return {name: (s.size, s.contents) for name, s in self.sections.items() if s.kind == kind}

    def relocations(self):
        return {name: sorted(s.relocations) for name, s in self.sections.items() if s.relocations}


def section_kind(name, kind):
    if name in (".eh_frame", ".gcc_except_table", "__eh_frame", "__compact_unwind", "__gcc_except_tab"):
        return "unwind"
    return {"TEXT": "code", "DATA": "data", "BSS": "data"}.get(kind)


def read_objects(tool, files):
    """LLVM uses one section/symbol/relocation display for both object formats."""
    output = subprocess.check_output([tool, "-h", "-t", "-r", "-s", *files], text=True)
    objects = {}
    current = section = mode = None
    for line in output.splitlines():
        header = re.fullmatch(r"(.+):\s+file format (.+)", line)
        if header:
            current = objects[Path(header[1])] = Object(header[2])
            mode = None
        elif line == "Sections:":
            mode = "sections"
        elif line == "SYMBOL TABLE:":
            mode = "symbols"
        elif line.startswith("RELOCATION RECORDS FOR ["):
            section = current.sections.get(line.split("[", 1)[1].split("]", 1)[0])
            mode = "relocations"
        elif line.startswith("Contents of section "):
            name = line.removeprefix("Contents of section ").removesuffix(":").split(",")[-1]
            section = current.sections.get(name)
            mode = "contents"
        elif mode == "sections":
            row = line.split()
            if len(row) == 5 and row[0].isdigit() and (kind := section_kind(row[1], row[4])):
                current.sections[row[1]] = Section(int(row[2], 16), int(row[3], 16), kind, row[4] == "BSS")
        elif mode == "symbols" and re.match(r"^[0-9a-f]+\s", line):
            row = line.split()
            if "*UND*" in row:
                current.imports.add(row[-1])
            else:
                # Normalize symbols to section-relative offsets. Local labels can
                # be targets of relocations, even when their names never escape.
                for item in row[2:-1]:
                    name = item.split(",")[-1]
                    if name in current.sections:
                        current.symbols[row[-1]] = (row[1], name, int(row[0], 16) - current.sections[name].address)
                        if row[1] in ("g", "w", "u"):
                            current.exports.add(row[-1])
                        break
        elif mode == "relocations" and section and re.match(r"^[0-9a-f]+\s", line):
            section.relocations.append(" ".join(line.split()))
        elif mode == "contents" and section and re.match(r"^\s*[0-9a-f]+\s", line):
            # llvm-objdump separates its ASCII rendering with two spaces.
            words = line.strip().partition("  ")[0].split()[1:]
            section.contents.extend(bytes.fromhex("".join(words)))
    for path, obj in objects.items():
        for name, s in obj.sections.items():
            if not s.zero_fill and len(s.contents) != s.size:
                raise ValueError(f"{path} {name}: read {len(s.contents)} of {s.size} bytes")
    return objects


def differences(before, after):
    changed = [kind for kind in ("code", "data", "unwind") if before.contents(kind) != after.contents(kind)]
    if before.relocations() != after.relocations():
        changed.append("relocations")
    if before.symbols != after.symbols:
        changed.append("symbol_offsets")
    if before.imports != after.imports:
        changed.append("imports")
    return changed


def runtime_imports(units, runtime):
    """Follow imported names through linked provider objects to the Vive runtime."""
    imports = set(units["kernel"].imports)
    reachable = {"kernel"}
    while additions := {name for name, obj in units.items() if name not in reachable and obj.exports & imports}:
        reachable.update(additions)
        for name in additions:
            imports.update(units[name].imports)
    return sorted(imports & runtime.exports), reachable


def inventory(build, tool, selected):
    report = json.loads(build.read_text())
    manifest = report["manifest"]
    native = build.parent / "native"
    cases = Counter(row["kernel"] for row in report["cases"])
    keys = sorted(selected or report["products"])
    arm_names = ("before", "after")
    paths = {}
    for key in keys:
        spec = manifest["kernels"][key]
        providers = [Path(s).stem for s in (*spec.get("runtime_sources", []), *spec.get("providers", []))]
        for arm in arm_names:
            product = report["products"][key]["arms"][arm]
            paths[key, arm] = {"kernel": native / key / Path(product["object"]).name}
            paths[key, arm].update({p: native / key / f"{arm}-{p}.o" for p in providers})
    runtime_paths = {arm: native / f"runtime-{arm}.o" for arm in arm_names}
    objects = read_objects(tool, list(runtime_paths.values()))
    runtime = {arm: objects[p] for arm, p in runtime_paths.items()}
    runtime_changes = differences(runtime["before"], runtime["after"])
    rows = {}
    for offset in range(0, len(keys), 12):
        group = keys[offset:offset + 12]
        files = [f for key in group for arm in arm_names for f in paths[key, arm].values()]
        objects = read_objects(tool, files)
        for key in group:
            units = {arm: {label: objects[f] for label, f in paths[key, arm].items()} for arm in arm_names}
            kernel = differences(units["before"]["kernel"], units["after"]["kernel"])
            imported = {arm: runtime_imports(units[arm], runtime[arm]) for arm in arm_names}
            used = imported["before"][1] | imported["after"][1]
            providers = {p: delta for p in sorted(used - {"kernel"})
                         if (delta := differences(units["before"][p], units["after"][p]))}
            calls = {arm: names for arm, (names, _) in imported.items() if names}
            if kernel:
                classification = "changed_kernel"
            elif providers:
                classification = "changed_provider"
            elif calls and runtime_changes:
                classification = "runtime_dependent"
            else:
                classification = "identical"
            row = {"cases": cases[key], "classification": classification}
            if kernel:
                row["kernel_differences"] = kernel
            if providers:
                row["provider_differences"] = providers
            if calls:
                row["runtime_imports"] = calls
            rows[key] = row
    return {
        "suite_revision": manifest["suite_revision"], "workload_dirty": manifest["workload_dirty"],
        "compilers": {arm: manifest["compilers"][arm]["revision"] for arm in arm_names},
        "object_format": runtime["before"].format,
        "objdump": subprocess.check_output([tool, "--version"], text=True).splitlines()[0],
        "runtime_differences": runtime_changes,
        "kernel_counts": dict(sorted(Counter(v["classification"] for v in rows.values()).items())),
        "case_counts": {kind: sum(v["cases"] for v in rows.values() if v["classification"] == kind)
                        for kind in sorted({v["classification"] for v in rows.values()})},
        "kernels": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="stock build.json or the directory containing it")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--kernel", action="append", help="limit inspection to a named kernel; repeatable")
    parser.add_argument("--objdump", help="llvm-objdump executable")
    args = parser.parse_args()
    tool = args.objdump or shutil.which("llvm-objdump") or subprocess.check_output(
        ["xcrun", "--find", "llvm-objdump"], text=True).strip()
    build = args.build / "build.json" if args.build.is_dir() else args.build
    result = inventory(build.resolve(), tool, args.kernel)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['object_format']} {result['kernel_counts']} kernels, {result['case_counts']} cases")


if __name__ == "__main__":
    main()
