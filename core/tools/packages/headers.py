"""Project checked catalogs, entry declarations and inline bodies into C/C++ headers."""
from itertools import pairwise
import math
from pathlib import Path
import struct
from urllib.parse import quote

from manifest import SDK_ROOT


def code_number(n):
    return str(n) if n < 2**63 else hex(n)


def code_string(encoded):
    # A fixed-width octal escape cannot consume a following digit.
    return '"' + ''.join(chr(b) if 32 <= b < 127 and b not in b'"?\\'
                         else f'\\{b:03o}' for b in bytes.fromhex(encoded)) + '"'


def code_attribute(ty, value):
    if ty == "bytes":
        return code_string(value)
    if ty in ("f32", "f64"):
        # The checked header contains IEEE bits. Binary32 widens exactly
        # here and a hexadecimal literal keeps that value in C and C++.
        single = ty == "f32"
        raw = int(value).to_bytes(4 if single else 8, "little")
        number, = struct.unpack("<f" if single else "<d", raw)
        if math.isinf(number):
            return ("-" if number < 0 else "") + ("HUGE_VALF" if single else "HUGE_VAL")
        return number.hex() + ("f" if single else "")
    return code_number(int(value))


def code_rows(body, *, names_only=False):
    head = body[0]["words"]
    if head[0] == "columns" and any(":" in field for field in head[1:]):
        types = [field.split(":")[1] for field in head[1:]]
        for n, row in enumerate(body[1:]):
            name, *values = row["words"]
            attrs = () if names_only else [code_attribute(ty, v) for ty, v in zip(types, values, strict=True)]
            yield name, code_number(n), *attrs
    else:
        for i, member in enumerate(name for row in body for name in row["words"]):
            name, _, ordinal = member.partition("=")
            yield name, code_number(int(ordinal) if ordinal else i)


CODE_PROJECTIONS = b"""\
#ifndef VV_CODE_PROJECTIONS
#define VV_CODE_PROJECTIONS
#define VV_CODE_FIRST(value, ...) value
#define VV_CODE_MEMBER(name, ...) name = VV_CODE_FIRST(__VA_ARGS__, 0),
#define VV_CODE_NAME(name, ...) #name,
#define VV_CODE_VALUE(name, index, value) value,
#define VIVE_MEMBERS(family) VIVE_CODES_##family(VV_CODE_MEMBER)
#define VIVE_NAMES(family) VIVE_CODES_##family(VV_CODE_NAME)
#define VIVE_VALUES(family) VIVE_CODES_##family(VV_CODE_VALUE)
#endif
"""


CPP_KEYWORDS = frozenset("""
alignas alignof and and_eq asm auto bitand bitor bool break case catch char char16_t char32_t
char8_t class co_await co_return co_yield compl concept const const_cast consteval constexpr
constinit continue decltype default delete do double dynamic_cast else enum explicit export extern
false float for friend goto if inline int long mutable namespace new noexcept not not_eq nullptr
operator or or_eq private protected public register reinterpret_cast requires restrict return short
signed sizeof static static_assert static_cast struct switch template this thread_local throw true
try typedef typeid typeof typeof_unqual typename union unsigned using virtual void volatile wchar_t while xor xor_eq
""".split())


def cpp_name(name):
    return (name.isascii() and name.isidentifier() and name[0].isalpha()
            and "__" not in name and name not in CPP_KEYWORDS)


def cpp_types(types):
    # Declaration extents name public objects and C carriers. Escaped
    # compound labels start with a digit. Their C names remain available.
    aliases, values = [], []
    for ty in types:
        _, kind, name = ty.split("_", 2)
        if not cpp_name(name):
            continue
        if kind == "obj":
            aliases.append(f"#ifndef {name}\nusing {name} = ::{ty};\n#endif")
        elif kind in ("owned", "snapshot"):
            values.append(f"#ifndef {name}\nusing {name} = ::vv_val_{name};\n#endif")
    if values:
        aliases.extend(["#if defined(VIVE_CPP_SPANS) && __cplusplus >= 202002L", *values, "#endif"])
    if not aliases:
        return b""
    return ("\n#if defined(VIVE_CPP_NAMES) && defined(__cplusplus) && __cplusplus >= 201703L\n"
            "namespace vive::types {\n" + "\n".join(aliases) + "\n}\n#endif\n").encode()


def cpp_functions(package, exports):
    if not cpp_name(package):
        return b""
    members = [f"#ifndef {name}\nVV_CPP_FUNCTION({name}, {symbol})\n#endif"
               for name, symbol in sorted(exports.items()) if cpp_name(name)]
    if not members:
        return b""
    # Look up the selected entry at the first use in each translation unit.
    # A deduced member type would instantiate unused workers in debug builds.
    return (f"""
#if defined(VIVE_CPP_NAMES) && defined(VIVE_CPP_SPANS) && __cplusplus >= 202002L && !defined({package})
extern "C++" {{ namespace vive {{
namespace {{ template<auto F> constexpr auto entry_address(); }}
namespace functions {{ namespace {{
#define VV_CPP_FUNCTION(name, symbol) static constexpr decltype(::vive::borrowed::symbol)& name = *_select<&::vive::borrowed::symbol>();
template<class = void> class _functions_{package} {{
  template<auto F> static constexpr auto _select() {{
    if constexpr (requires {{ ::vive::entry_address<F>(); }}) return ::vive::entry_address<F>();
    else return F;
  }}
public:
""" + "\n".join(members) + f"""
}};
#undef VV_CPP_FUNCTION
using {package} = _functions_{package}<>;
}} }} }} }}
#endif
""").encode()


def code_enum(header, rows):
    """Expose exactly the C projection when every C++ identifier is available."""
    _, family, _, macro = header["words"]
    names = [family] + [row[0] for row in rows]
    if not all(map(cpp_name, names)):
        return
    # Shared imports name one declaration. Different providers must not
    # silently choose each other's enum based on include order.
    guard = f'VV_ENUM_{header["file"].encode().hex()}_{family}'
    available = " && ".join(f"!defined({n})" for n in [guard, *names])
    largest = max(int(row[1], 0) for row in rows)
    # All C++ targets can represent values up to 32767 as int.
    width = f"\n#if INT_MAX < {hex(largest)}\n : ::uint64_t\n#endif\n" if largest > 32767 else " "
    return (f"#if {available}\n#define {guard}\n"
            f"enum class {family}{width}{{ {macro}(VV_CODE_MEMBER) }};\n#endif")


def row_macro(name, rows):
    used = {cell for row in rows for cell in row[:2] if cell.startswith('ITEM')}
    parameter = "ITEM"
    while parameter in used:
        parameter += "_"
    lines = [f"#define {name}({parameter})"]
    lines.extend(f"  {parameter}({', '.join(row)})" for row in rows)
    return (" \\\n".join(lines) + "\n").encode()


def code_macros(headers):
    enums = []
    tables = []
    for module in headers:
        for declaration in module["declarations"]:
            words = declaration["header"]["words"]
            if words[:1] != ["codes"] or len(words) != 4:
                continue
            if not tables:
                yield CODE_PROJECTIONS
            rows = list(code_rows(declaration["body"]))
            if any(v in ("HUGE_VALF", "HUGE_VAL", "-HUGE_VALF", "-HUGE_VAL") for row in rows for v in row[2:]):
                yield b"#include <math.h>\n"
            yield row_macro(words[3], rows)
            tables.append((words[1], words[3], str(len(rows)), str(len(rows[0]) - 2)))
            if enum := code_enum(declaration["header"], rows):
                enums.append(enum)
    macros = {table[1] for table in tables}
    if tables and "VIVE_CODE_TABLES" not in macros:
        name = "VV_CODE_TABLE_LIST"
        while name in macros:
            name += "_"
        yield b"#ifdef VIVE_CODE_TABLES\n"
        yield row_macro(name, tables)
        yield f"VIVE_CODE_TABLES({name})\n#undef {name}\n#endif\n".encode()
    if enums:
        yield ("#if defined(VIVE_CPP_NAMES) && defined(__cplusplus) && __cplusplus >= 201703L\n"
               "#include <limits.h>\n#include <stdint.h>\nnamespace vive::codes {\n" +
               "\n".join(enums) + "\n}\n#endif\n").encode()


GENERATED_HEADER = b"/* Generated package header by Vive. */\n"
SPLIT_HEADER = GENERATED_HEADER + b"#pragma once\n"


def inline_path(origin, root):
    package, source = origin["package"], origin["path"]
    prefix = "" if package == root else "@" + quote(package, safe="@") + "/"
    path = Path(source)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"expected a package-relative source, got {source!r}")
    path = Path(quote(source)).with_suffix(".h")
    # Quoted includes in the body must still resolve to the runtime.
    if (SDK_ROOT / "runtime" / path.name).is_file():
        path = path.with_name("@" + path.name)
    return "inline/" + prefix + path.as_posix()


def share_types(first, fragment, extents, begin=0, end=None, shared=None):
    """Keep the first public declaration, in dependency order, for each C type.

    Each extent lies outside the entry guard and keeps its own type guard.
    Retain a different layout with the same name so C still diagnoses it.
    """
    pieces = []
    pos = begin
    for extent in extents:
        name = extent["name"]
        start, stop = extent["start"], extent["stop"]
        declaration = fragment[start:stop]
        previous = first.get(name)
        if previous is None and shared:
            previous = shared.get(name)
        if previous == declaration:
            pieces.append(fragment[pos:start])
            pos = stop
        elif previous is None:
            first[name] = declaration
    if not pieces:
        return fragment[begin:end]
    pieces.append(fragment[pos:end])
    return b"".join(pieces)


def render(root, exports, store, entries, modules, preamble, origin_of=None):
    """Build one public header, optionally moving inline bodies to sibling files."""
    split = root.split_headers and origin_of is not None
    declarations, bodies, first = [], {}, {}
    if split:
        entries = sorted(entries)
    for _, key, extents, splits in entries:
        fragment = store.get("entry-header", key)
        if not split or not splits:
            declarations.append(share_types(first, fragment, extents))
            continue
        # Both sets of byte offsets come from the writer in emission order.
        index = 0
        parts = [(None, 0), *splits, (None, len(fragment))]
        for (name, start), (_, stop) in pairwise(parts):
            begin = index
            while index < len(extents) and extents[index]["start"] < stop:
                index += 1
            part = fragment, extents[begin:index], start, stop
            if name is None:
                declarations.append(share_types(first, *part))
            else:
                path = inline_path(origin_of(name), root.identity)
                bodies.setdefault(path, []).append(part)
    declarations.extend(code_macros(modules))
    common = preamble + b"\n".join(declarations) + cpp_types(first) + cpp_functions(root.name, exports)
    if not split:
        return {"package.h": b"#pragma once\n" + common}
    headers = {"package-decls.h": SPLIT_HEADER + common}
    umbrella = ['#pragma once', '#include "package-decls.h"']
    for path, fragments in sorted(bodies.items()):
        # Load declarations before any function-like macros, in any include order.
        prefix = "../" * path.count("/")
        include = f'#include "{prefix}package-decls.h"\n'.encode()
        # Siblings can be included independently. Only package-decls.h
        # and earlier fragments in this header dominate each inline body.
        visible = {}
        text = (share_types(visible, *fragment, shared=first) for fragment in fragments)
        headers[path] = SPLIT_HEADER + include + b"\n".join(text) + cpp_types(visible)
        umbrella.append(f'#include "{path}"')
    headers["package.h"] = ("\n".join(umbrella) + "\n").encode()
    return headers
