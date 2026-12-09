"""Native C entry points backed by checked scalar exports."""

import re
from typing import NamedTuple

_INTEGERS = {f"{prefix}{width}_t" for prefix in ("uint", "int") for width in (8, 16, 32, 64)}
_POINTERS = {"void*", "const void*", "void(*)(void)"}
_TYPES = {t: t for t in _INTEGERS}
_TYPES.update({"int": "int32_t", "unsigned": "uint32_t", "size_t": "uint64_t", "uintptr_t": "uint64_t"})
_TYPES.update(dict.fromkeys(_POINTERS | {"caller"}, "uint64_t"))
_RETURN_ADDRESS = "(uintptr_t)__builtin_extract_return_addr(__builtin_return_address(0))"
_INCLUDES = "#include <stdlib.h>\n#include <stdint.h>\n"


class Entry(NamedTuple):
    name: str
    worker: str
    arguments: tuple[str, ...]
    result: str

    def declaration(self):
        args = []
        for i, t in enumerate(self.arguments):
            if t == "void(*)(void)":
                args.append(f"void (*vv_arg{i})(void)")
            elif t != "caller":
                args.append(f"{t} vv_arg{i}")
        return f"{self.result} {self.name}({', '.join(args) or 'void'})"

    def source(self, signature):
        expected = ["bool", *(_TYPES[t] for t in self.arguments)]
        if self.result != "void":
            expected.append(_TYPES[self.result] + " *")
        if expected != signature:
            raise ValueError(f"native.c_abi.{self.name} needs {self.worker}{expected}, found {signature}")
        args = []
        for i, t in enumerate(self.arguments):
            if t == "caller":
                args.append(_RETURN_ADDRESS)
            elif t in _POINTERS:
                args.append(f"(uintptr_t)vv_arg{i}")
            else:
                args.append(f"vv_arg{i}")
        attribute = "__attribute__((noinline)) " if "caller" in self.arguments else ""
        worker = f"vv_c_abi_{self.worker}"
        lines = [attribute + self.declaration() + " {"]
        if self.result == "void":
            lines.append(f"  (void){worker}({', '.join(args)});")
        else:
            args.append("&vv_result")
            lines.append(f"  {_TYPES[self.result]} vv_result = 0;")
            lines.append(f"  if (!{worker}({', '.join(args)})) return 0;")
            cast = f"({self.result})(uintptr_t)" if self.result in _POINTERS else ""
            lines.append(f"  return {cast}vv_result;")
        return "\n".join([*lines, "}", ""])


def entries(table, exports, reserved):
    if not isinstance(table, dict):
        raise ValueError("native.c_abi maps entry names to worker signatures")
    names = set(exports)
    workers = {}
    for name, spec in table.items():
        if (not re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", name) or name.startswith(("vv_", "vive__cleanup_"))
                or name in names or name in reserved):
            raise ValueError(f"native.c_abi needs a distinct public symbol, got {name!r}")
        pattern = r"([A-Za-z][A-Za-z_0-9]*)\s*\((.*)\)\s*->\s*(.*)"
        found = re.fullmatch(pattern, spec) if isinstance(spec, str) else None
        if not found:
            raise ValueError(f"native.c_abi.{name} expects worker(arguments) -> result")
        worker, args, result = found.groups()
        if worker not in names:
            raise ValueError(f"native.c_abi.{name}: unknown exported worker {worker!r}")
        args = tuple(s.strip() for s in args.split(",")) if args.strip() else ()
        if set(args) - _TYPES.keys() or (result != "void" and
                (result not in _TYPES or result in ("caller", "void(*)(void)"))):
            raise ValueError(f"native.c_abi.{name}: unsupported native type in {spec!r}")
        workers.setdefault(worker, []).append(Entry(name, worker, args, result))
    return workers


def declarations(entries):
    if not entries:
        return ""
    lines = [_INCLUDES, '#ifdef __cplusplus', 'extern "C" {', '#endif']
    for workers in entries.values():
        lines.extend(entry.declaration() + ";" for entry in workers)
    return "\n".join([*lines, '#ifdef __cplusplus', '}', '#endif', ''])


def wrap(code, entries, signatures):
    # Both public spellings enter one private worker. In particular a C ABI
    # call in a second loaded image must reach that image's own global state.
    raw = [entry.source(signatures.get(entry.worker)) for entry in entries]
    before = [_INCLUDES, "#include <stdbool.h>"]
    after = []
    for name in dict.fromkeys(e.worker for e in entries):
        types = signatures[name][1:]
        args = [f"x{i}" for i in range(len(types))]
        params = ", ".join(f"{t} {x}" for t, x in zip(types, args)) or "void"
        local = f"vv_c_abi_{name}"
        before.extend([f"static bool {local}({params});", f"#define {name} {local}"])
        after.extend([f"#undef {name}", f"bool {name}({params}) {{ return {local}({', '.join(args)}); }}"])
    return "\n".join([*before, code, '#ifdef __cplusplus', 'extern "C" {', '#endif',
                      *after, *raw, '#ifdef __cplusplus', '}', '#endif', ''])
