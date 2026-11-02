"""Measure linked compiler text and its project-object contributions with GNU ELF tools."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
import tempfile


def project_symbols(ir):
    objects = list(ir.rglob("*.c.o.export"))
    owners = defaultdict(set)
    lines = subprocess.check_output(["nm", "-A", "-P", "--defined-only", *objects], text=True)
    for line in lines.splitlines():
        path, separator, symbol = line.partition(": ")
        fields = symbol.split()
        if separator and len(fields) >= 4 and fields[1] in ("t", "T", "w", "W"):
            unit = str(Path(path).relative_to(ir)).removesuffix(".c.o.export")
            owners[fields[0]].add(unit.replace("Vive/Values/", "Vive/Core/"))
    return owners


def linked_text(image, owners):
    rows = subprocess.check_output(["objdump", "-h", "-j", ".text", image], text=True).splitlines()
    section = next(line.split() for line in rows if line.split()[1:2] == [".text"])
    size, start = int(section[2], 16), int(section[3], 16)
    extents = defaultdict(list)
    symbols = subprocess.check_output(["nm", "-n", "-S", "--defined-only", image], text=True)
    for line in symbols.splitlines():
        fields = line.split(maxsplit=3)
        if len(fields) == 4 and fields[2] in ("t", "T", "w", "W"):
            address, length = int(fields[0], 16), int(fields[1], 16)
            if length and start <= address and address + length <= start + size:
                extents[(address, length)].append(fields[3])
    last = start
    modules = Counter()
    for (address, length), names in sorted(extents.items()):
        right = address + length
        new_bytes = right - max(last, address)
        if new_bytes <= 0:
            continue
        candidates = set().union(*(owners[name] for name in names))
        if len(candidates) == 1:
            owner = candidates.pop()
        elif candidates:
            owner = "<ambiguous object>"
        else:
            owner = "<runtime or unassigned>"
        modules[owner] += new_bytes
        last = right
    modules["<alignment or unlabelled>"] = size - sum(modules.values())
    return dict(modules)


def footprint(core, stripped):
    image = core / ".lake/build/bin/nativeC"
    sections = {}
    listing = subprocess.check_output(["readelf", "-SW", image], text=True)
    for line in listing.splitlines():
        match = re.match(r"\s*\[\s*\d+\]\s+(\.\S+)\s+\S+\s+[\da-fA-F]+\s+[\da-fA-F]+\s+([\da-fA-F]+)\s+", line)
        if match:
            sections[match.group(1)] = int(match.group(2), 16)
    subprocess.run(["strip", "--strip-unneeded", "-o", stripped, image], check=True)
    return dict(elf_bytes=image.stat().st_size, stripped_bytes=stripped.stat().st_size, sections=sections,
                text_modules=linked_text(image, project_symbols(core / ".lake/build/ir")))


def compare(cores):
    with tempfile.TemporaryDirectory(prefix="vive-compiler-images-") as directory:
        return {role: footprint(core, Path(directory) / role) for role, core in cores.items()}
