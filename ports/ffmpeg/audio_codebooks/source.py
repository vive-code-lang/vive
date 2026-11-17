"""Translate declarative FFmpeg C initializers into reproducible checked Surface tables."""
from dataclasses import dataclass, replace
from difflib import unified_diff
from itertools import groupby
from math import prod
from pathlib import Path
import re
import subprocess

from .images import Layout, WIDTH, single_table

PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
TYPE = "|".join(WIDTH)
DECL = re.compile(
    rf"^(?:(?P<plain>(?:static )?const) (?P<type>{TYPE}) (?P<name>\w+)"
    rf"|DECLARE_ALIGNED\((?P<align>\d+),\s*(?P<qualified>(?:static )?const) "
    rf"(?P<atype>{TYPE}),\s*(?P<aname>\w+)\))"
    r"\s*(?:\[[^\]]*\])+\s*=\s*\{.*?\}\s*;", re.M | re.S)


@dataclass
class Array:
    layout: Layout
    entries: list
    start: int
    end: int


def llvm_words(clang, ffmpeg, config, file, expressions):
    # Let the C frontend evaluate dimensions (enums, sizeof), typed scalar
    # operations and constant expressions after resolving the declaring header.
    source = [f'#include "libavcodec/{file}"', "#include <stdint.h>",
              "const uint64_t vive_source_words[] = {", *[expr + "," for expr in expressions], "1};"]
    ir = subprocess.check_output(
        [clang, "-std=c17", "-w", "-D_ISOC11_SOURCE", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
         "-I", ffmpeg / "compat/stdbit", "-I", config, "-I", ffmpeg, "-x", "c", "-S",
         "-emit-llvm", "-o", "-", "-"], input="\n".join(source), text=True)
    line = next(l for l in ir.splitlines() if l.startswith("@vive_source_words ="))
    return [int(x) & ((1 << 64) - 1) for x in re.findall(r"\bi64 (-?\d+)", line)][:-1]


def elements(text):
    stack = [[]]
    parens = 0
    word = []
    for token in re.findall(r"[(){},]|[^(){},]+", text):
        if parens or token not in "{,}":
            parens += (token == "(") - (token == ")")
            word.append(token)
            continue
        if scalar := "".join(word).strip():
            stack[-1].append(scalar)
        word.clear()
        if token == "{":
            nested = []
            stack[-1].append(nested)
            stack.append(nested)
        elif token == "}":
            stack.pop()
    if scalar := "".join(word).strip():
        stack[-1].append(scalar)
    return stack[0]


def flatten(rows, dims):
    stride = prod(dims[1:])
    entries = []
    for row in rows:
        if isinstance(row, list):
            entries.extend(["0"] * (-len(entries) % stride))
            entries.extend(flatten(row, dims[1:]))
        else:
            entries.append(row)
    total = dims[0] * stride if dims[0] else len(entries) + (-len(entries) % stride)
    if len(entries) > total:
        raise ValueError("initializer exceeds its declared dimensions")
    return entries + ["0"] * (total - len(entries))


def read_arrays(clang, ffmpeg, config, file, caller, raw, exclude_prefixes):
    decls = [m for m in DECL.finditer(raw) if not (m["name"] or m["aname"]).startswith(exclude_prefixes)]
    path = ffmpeg / "libavcodec" / file
    pre = subprocess.check_output([clang, "-E", "-P", "-I", config, "-I", ffmpeg, path], text=True)
    declarations = []
    dims = []
    for m in decls:
        name = m["name"] or m["aname"]
        value = re.search(r"\b" + name + r"\s*((?:\[[^\]]*\])+)\s*=\s*\{(.*?)\}\s*;", pre, re.S)
        rank = value[1].count("[")
        element = name
        for _ in range(rank):
            dims.append(f"sizeof({element}) / sizeof({element}[0])")
            element += "[0]"
        declarations.append((m, name, rank, value[2]))
    context = caller + ".c"
    shapes = iter(llvm_words(clang, ffmpeg, config, context, dims))
    section = 0
    data = []
    for m, name, rank, body in declarations:
        if data and re.sub(r"/\*.*?\*/|//[^\n]*", "", raw[data[-1].end:m.start()], flags=re.S).strip():
            section += 1
        shape = tuple(next(shapes) for _ in range(rank))
        layout = Layout(f"{path.stem}_{section}", name, m["type"] or m["atype"], shape,
                        "static" in (m["plain"] or m["qualified"]), int(m["align"] or 0))
        data.append(Array(layout, flatten(elements(body), shape), m.start(), m.end()))
    return data


def evaluate(clang, ffmpeg, config, caller, data):
    keys = dict.fromkeys((t.layout.ctype, x) for t in data for x in t.entries)
    expressions = [f"__builtin_bit_cast(uint{WIDTH[ctype]}_t, ({ctype})({x}))" for ctype, x in keys]
    return dict(zip(keys, llvm_words(clang, ffmpeg, config, caller + ".c", expressions), strict=True))


def notice(source, relative):
    copyright_lines = [line.strip(" *") for line in source[:source.index("*/")].splitlines()
                       if "copyright" in line.lower()]
    return "\n".join([f"# FFmpeg n8.1.1 ({PIN}), {relative}.", *("# " + line for line in copyright_lines),
                      "# SPDX-License-Identifier: LGPL-2.1-or-later", ""])


def module(tables, bits, heading):
    lines = [heading]
    for array in tables:
        t = array.layout
        lines.extend([f"# {t.declaration()}", f"table {t.name} u{WIDTH[t.ctype]}"])
        values = [bits[t.ctype, expr] for expr in array.entries]
        fmt = f"0{WIDTH[t.ctype] // 4}x"
        words = ["0x" + format(v, fmt) if t.ctype in ("float", "double") else str(v) for v in values]
        lines.extend("  " + " ".join(words[i:i + 12]) for i in range(0, len(words), 12))
        lines.extend(["end", ""])
    return "\n".join(lines)


def source_overlay(raw, tables, feature, directory):
    guard = "CONFIG_LIBVIVE_" + feature.upper().replace("-", "_")
    chunks = [(section, list(group)) for section, group in groupby(tables, lambda t: t.layout.section)]
    for section, group in reversed(chunks):
        start, end = group[0].start, group[-1].end
        newline = "" if raw[end:end + 1] == "\n" else "\n"
        raw = (raw[:start] + f"#if {guard}\n#include <{directory}/{section}.h>\n#else\n"
               + raw[start:end] + "\n#endif" + newline + raw[end:])
    first = raw.index("#include")
    return raw[:first] + '#include "config.h"\n' + raw[first:]


def configure_option(source, feature, description, header):
    name = "libvive_" + feature.replace("-", "_")
    source = source.replace("  --enable-libfribidi", f"  --enable-libvive-{feature} {description} [no]\n  --enable-libfribidi", 1)
    source = source.replace("    libfribidi\n", f"    {name}\n    libfribidi\n", 1)
    return source.replace("enabled libfribidi ", f"enabled {name} && require_headers {header}\nenabled libfribidi ", 1)


def import_package(ffmpeg, config, clang, dest, feature, description, header, units, *,
                   extra_arrays=None, exclude_prefixes=(), banks=single_table):
    dest.mkdir(exist_ok=True, parents=True)
    original = (ffmpeg / "configure").read_text()
    files = [("configure", original, configure_option(original, feature, description, header))]
    for file, caller in units.items():
        rel = "libavcodec/" + file
        raw = (ffmpeg / rel).read_text()
        data = read_arrays(clang, ffmpeg, config, file, caller, raw, exclude_prefixes)
        if extra_arrays and file in extra_arrays:
            data.extend(extra_arrays[file](raw))
            data.sort(key=lambda a: a.start)
        words = evaluate(clang, ffmpeg, config, caller, data)
        surface = []
        for table in data:
            offset = 0
            for bank, shape in banks(table.layout):
                count = prod(shape)
                surface.append(replace(table, layout=replace(table.layout, name=bank, shape=shape),
                                       entries=table.entries[offset:offset + count]))
                offset += count
        heading = notice(raw, rel)
        (dest / Path(file).with_suffix(".vive")).write_text(module(surface, words, heading))
        (dest / Path(file).with_suffix(".abi")).write_text(heading + "\n" + "\n".join(t.layout.line() for t in data) + "\n")
        files.append((rel, raw, source_overlay(raw, data, feature, header.split("/")[0])))
    with (dest / "ffmpeg.patch").open("w") as patch:
        for rel, raw, updated in files:
            patch.writelines(unified_diff(raw.splitlines(True), updated.splitlines(True),
                                          "a/" + rel, "b/" + rel, n=3))


def cli(generate, default):
    import argparse
    p = argparse.ArgumentParser(description=generate.__doc__)
    p.add_argument("ffmpeg", type=Path)
    p.add_argument("config", type=Path, help="configured FFmpeg 8.1.1 build")
    p.add_argument("--clang", default="clang")
    p.add_argument("--output", default=default, type=Path)
    args = p.parse_args()
    generate(args.ffmpeg, args.config, args.clang, args.output)
