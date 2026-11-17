"""Clang record layouts and checked byte addresses for C buffer lifting."""
from dataclasses import dataclass, replace
from math import prod
import re

from scalar import IntegerExpressions


def plus(a, b):
    if a == "0" or b == "0":
        return b if a == "0" else a
    return f"({a} + {b})"


def scaled(index, size):
    if index.isdecimal():
        return str((int(index) * size) % (1 << 64))
    return index if size == 1 else f"({index} * {size})"


@dataclass(frozen=True)
class Address:
    base: str
    start: str
    offset: str = "0"
    extent: int | None = None  # Size of an embedded C array, in bytes.
    maximum: int | None = 0  # A proved nonnegative upper bound for offset.

    def at(self, offset, maximum=None):
        if offset.isdecimal():
            maximum = int(offset)
        bound = self.maximum + maximum if self.maximum is not None and maximum is not None else None
        return replace(self, offset=plus(self.offset, offset), maximum=bound)

    def index(self):
        return plus(self.start, self.offset)


def record_layouts(ast, layouts, integers):
    """Pair Clang's field declaration IDs with target layout byte offsets."""
    offsets, sizes = {}, {}
    for tag, name, size, values in re.findall(
            r"Type: (struct|union) ([^\n]+)\n.*?\bSize:(\d+).*?FieldOffsets: \[([^\]]*)\]", layouts, re.S):
        key = tag + " " + name
        sizes[key] = int(size) // 8
        offsets[key] = [int(n.strip()) for n in values.split(",") if n.strip()]
    result, packed = {}, set()
    for decl in ast["inner"]:
        if decl["kind"] != "RecordDecl" or decl.get("tagUsed") not in ("struct", "union"):
            continue
        members = [m for m in decl.get("inner", []) if m["kind"] == "FieldDecl"]
        tag = decl["tagUsed"] + " " + decl.get("name", "")
        positions = offsets.get(tag)
        if not positions or len(positions) != len(members):
            continue
        attributes = {m["kind"] for m in decl.get("inner", [])}
        if len(members) == 1 and positions == [0] and {"PackedAttr", "MayAliasAttr"} <= attributes:
            packed.add(tag)
        if decl["tagUsed"] == "union" and tag not in packed:
            continue
        for m, position in zip(members, positions):
            if not m.get("isBitfield") and position % 8 == 0:
                result[m["id"]] = (position // 8, IntegerExpressions.spelling(m))
    for decl in ast["inner"]:
        if decl["kind"] == "TypedefDecl" and decl.get("type"):
            target = IntegerExpressions.spelling(decl)
            if target in sizes:
                sizes[decl["name"]] = sizes[target]
                if target in packed:
                    packed.add(decl["name"])
    return RecordLayouts(result, sizes, packed, integers)


def pointer_type(spelling):
    pointee, star, qualifiers = spelling.rpartition("*")
    if star and all(v in ("restrict", "const") for v in qualifiers.split()):
        return pointee.strip()
    return None



@dataclass(frozen=True)
class RecordLayouts:
    members: dict
    sizes: dict
    packed_aliases: set
    integers: dict

    def byte_size(self, spelling):
        base, _, dimensions = spelling.removeprefix("const ").partition("[")
        base = base.strip()
        if base in self.sizes:
            size = self.sizes[base]
        elif base in self.integers:
            size = self.integers[base].bits // 8
        else:
            raise ValueError(f"unsupported buffer element {spelling}")
        if not dimensions:
            return size
        if not re.fullmatch(r"(?:\[\d+\])+", "[" + dimensions):
            raise ValueError(f"expected a fixed-size array, got {spelling}")
        return size * prod(int(n) for n in re.findall(r"\d+", dimensions))
