"""Materialize checked scalar arrays in the static ABI of their FFmpeg consumers."""
from dataclasses import dataclass
from itertools import groupby
from math import prod
from pathlib import Path
import struct

from upstream.registration import checked_tables

WIDTH = {"int8_t": 8, "uint8_t": 8, "int16_t": 16, "uint16_t": 16,
         "int": 32, "int32_t": 32, "uint32_t": 32, "float": 32, "double": 64}


@dataclass
class Layout:
    section: str
    name: str
    ctype: str
    shape: tuple
    local: bool
    align: int

    def line(self):
        return "\t".join((self.section, self.name, self.ctype, "x".join(map(str, self.shape)),
                          "static" if self.local else "extern", str(self.align)))

    @classmethod
    def parse(cls, line):
        section, name, ctype, dims, scope, align = line.split()
        return cls(section, name, ctype, tuple(map(int, dims.split("x"))), scope == "static", int(align))

    def declaration(self):
        qualified = ("static " if self.local else "") + "const " + self.ctype
        prefix = (f"DECLARE_ALIGNED({self.align}, {qualified}, {self.name})" if self.align
                  else f"{qualified} {self.name}")
        return prefix + "".join(f"[{n}]" for n in self.shape)


def layouts(module):
    return [Layout.parse(line) for line in module.with_suffix(".abi").read_text().splitlines()
            if line and not line.startswith("#")]


def single_table(layout):
    return [(layout.name, layout.shape)]


def c_value(word, ctype):
    width = WIDTH[ctype]
    if ctype in ("float", "double"):
        value, = struct.unpack(">f" if width == 32 else ">d", word.to_bytes(width // 8, "big"))
        return value.hex() + ("f" if width == 32 else "")
    if ctype.startswith("int") and word >= (1 << (width - 1)):
        word -= 1 << width
    return str(word)


def initializer(values, shape):
    if len(shape) == 1:
        row = [next(values) for _ in range(shape[0])]
        if len(row) <= 12:
            return "{ " + ", ".join(row) + " }"
        return "{\n" + ",\n".join("    " + ", ".join(row[i:i+12]) for i in range(0, len(row), 12)) + "\n}"
    return "{\n" + ",\n".join(initializer(values, shape[1:]) for _ in range(shape[0])) + "\n}"


def materialize(directory, native, modules, *, banks=single_table, members=None):
    directory.mkdir(parents=True, exist_ok=True)
    for module in modules:
        rows = {name: (width, words) for name, width, words in checked_tables(native, module)}
        for section, group in groupby(layouts(module), lambda t: t.section):
            with (directory / (section + ".h")).open("w") as header:
                print("/* SPDX-License-Identifier: LGPL-2.1-or-later */", file=header)
                for table in group:
                    values = []
                    for name, shape in banks(table):
                        width, words = rows.pop(name)
                        if (width, len(words)) != (WIDTH[table.ctype], prod(shape)):
                            raise ValueError(f"{module}: {name} does not fit its C declaration")
                        values.extend(c_value(word, table.ctype) for word in words)
                    body = initializer(iter(values), table.shape)
                    if section == members:
                        print(f".{table.name} = {body},", file=header)
                    else:
                        print(f"{table.declaration()} = {body};", file=header)
        if rows:
            raise ValueError(f"{module}: no native layout for {', '.join(rows)}")
    return directory
