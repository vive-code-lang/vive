"""Lift C integer loops with explicit byte-view bindings into logical Surface.

A binding names the Surface allocation for a C pointer, optionally followed
by an offset word (e.g. "packet@begin"). Bindings with the same allocation
share one loan and see each other's stores. A null binding selects the null
branch. The adapter supplies the actual lengths, offsets and native byte order.
"""
import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from scalar import Integer, IntegerExpressions, Module, target_types
from c_views import Address, plus, pointer_type, record_layouts, scaled


def changed_variables(node):
    ids = set()
    stack = [node]
    while stack:
        item = stack.pop()
        children = item.get("inner", [])
        if (item.get("kind") == "CompoundAssignOperator" or item.get("opcode") in ("=", "++", "--")):
            target = children[0]
            if target.get("kind") == "DeclRefExpr":
                ids.add(target["referencedDecl"]["id"])
        stack.extend(children)
    return ids


class Function(IntegerExpressions):
    def __init__(self, scalars, layouts, builtins, decl, spec):
        super().__init__(scalars.types, scalars.reference)
        self.layout = layouts
        self.decl, self.spec = decl, spec
        self.uses_signed_divmod = False
        self.libc = builtins
        self.locals, self.pointers = {}, {}
        self.changed = changed_variables(decl)
        self.used = {"nativeBig"}
        self.lines, self.indent = [], "  "

    def emit(self, text):
        self.lines.append(self.indent + text)

    def fresh(self, stem):
        name = stem
        index = 1
        while name in self.used:
            name = stem + str(index)
            index += 1
        self.used.add(name)
        return name

    def name_of(self, ref):
        if ref["id"] not in self.locals:
            raise ValueError("nonlocal access: " + ref["name"])
        return self.locals[ref["id"]]

    def pointee_size(self, n):
        pointee = pointer_type(self.spelling(n))
        if pointee is None:
            raise ValueError("expected a typed C pointer")
        return self.layout.byte_size(pointee)

    def check_subobject(self, address, size):
        if address.extent is not None and size > address.extent:
            raise ValueError("access wider than its embedded C object")
        if address.extent is not None and (address.maximum is None or address.maximum > address.extent - size):
            self.emit(f"guard {address.offset} <= {address.extent - size}")

    def address(self, n):
        kind, children = n["kind"], n.get("inner", [])
        if kind == "DeclRefExpr":
            key = n["referencedDecl"]["id"]
            if key in self.pointers and self.pointers[key] is not None:
                return self.pointers[key]
            raise ValueError("expected a bound, present buffer")
        if kind in ("ImplicitCastExpr", "CStyleCastExpr") and n["castKind"] == "BitCast":
            destination = pointer_type(self.spelling(n)).removeprefix("const ")
            source = self.pointee_size(children[0])
            if destination in self.layout.packed_aliases and source != 1:
                raise ValueError("a packed scalar view requires a byte pointer")
            if destination not in self.layout.packed_aliases and self.pointee_size(n) != source:
                raise ValueError("pointer reinterpretation changes the element size")
            return self.address(children[0])
        if kind == "ParenExpr" or kind in ("ImplicitCastExpr", "CStyleCastExpr") and n["castKind"] in (
                "LValueToRValue", "ArrayToPointerDecay", "NoOp"):
            return self.address(children[0])
        if kind == "MemberExpr":
            if n["referencedMemberDecl"] not in self.layout.members:
                raise ValueError("unsupported record member " + n["name"])
            offset, kind = self.layout.members[n["referencedMemberDecl"]]
            parent = self.address(children[0])
            at = parent.at(str(offset)).index()
            return Address(parent.base, at, extent=self.layout.byte_size(kind))
        if kind == "BinaryOperator" and n["opcode"] in ("+", "-"):
            left, right = children
            if n["opcode"] == "+" and not pointer_type(self.spelling(left)):
                left, right = right, left
            addr = self.address(left)
            delta = scaled(self.expression(right), self.pointee_size(left))
            return addr.at(delta if n["opcode"] == "+" else f"(0 - {delta})")
        if kind == "ArraySubscriptExpr":
            base, index = children
            addr, spelling = self.address(base), self.spelling(n)
            size, ty = self.layout.byte_size(spelling), self.integer(index)
            bound = None if ty.signed else ((1 << ty.bits) - 1) * size
            address = addr.at(scaled(self.expression(index), size), bound)
            if "[" in spelling or spelling.removeprefix("const ") in self.layout.sizes:
                self.check_subobject(address, size)
                return Address(address.base, address.index(), extent=size)
            return address
        if kind == "UnaryOperator" and n["opcode"] == "*":
            return self.address(children[0])
        if kind == "UnaryOperator" and n["opcode"] in ("++", "--"):
            target = children[0]
            if target["kind"] != "DeclRefExpr":
                raise ValueError("expected a pointer local")
            key = target["referencedDecl"]["id"]
            addr = self.address(target)
            old = self.fresh("offset")
            self.emit(f"{old} = {addr.offset}")
            self.increment(target, n["opcode"])
            return replace(addr, offset=old) if n["isPostfix"] else self.pointers[key]
        raise ValueError("unsupported pointer expression " + kind)

    @staticmethod
    def call_target(node):
        if node.get("kind") != "CallExpr":
            return None
        callee = node["inner"][0]
        if callee.get("castKind") not in ("BuiltinFnToFnPtr", "FunctionToPointerDecay"):
            return None
        return callee["inner"][0].get("referencedDecl", {}).get("name")

    @staticmethod
    def without_void_cast(node):
        if node.get("castKind") == "BitCast" and pointer_type(Module.spelling(node)) in ("void", "const void"):
            return node["inner"][0]
        return node

    @staticmethod
    def direct_pointer(node):
        while node["kind"] in ("ParenExpr", "ImplicitCastExpr", "CStyleCastExpr"):
            node = node["inner"][0]
        return node.get("referencedDecl", {}).get("id") if node["kind"] == "DeclRefExpr" else None

    def copy_bytes(self, node, fortified):
        args = node["inner"][1:]
        if len(args) != (4 if fortified else 3):
            raise ValueError("unsupported byte copy signature")
        dst, src = (self.address(self.without_void_cast(n)) for n in args[:2])
        length = self.expression(args[2])
        if not length.isdecimal():
            saved = self.fresh("copySize")
            self.emit(f"{saved} = {length}")
            length = saved
        if fortified:
            limit = args[3]
            if self.call_target(limit) == "__builtin_object_size":
                origin, selector = limit["inner"][1:]
                declare = self.direct_pointer(origin)
                if declare is None or declare != self.direct_pointer(args[0]) or selector.get("value") != "0":
                    raise ValueError("unsupported fortified object-size bound")
            else:
                self.emit(f"guard {length} <= {self.expression(limit)}")
        for buf in (dst, src):
            if buf.extent is not None:
                self.emit(f"guard {buf.offset} <= {buf.extent}, {length} <= ({buf.extent} - {buf.offset})")
        index = self.fresh("copied")
        self.emit(f"{index} = 0")
        self.emit(f"while {index} < {length}")
        self.emit(f"  {dst.base}[{plus(dst.index(), index)}] = {src.base}[{plus(src.index(), index)}]?")
        self.emit(f"  {index} += 1")

    def access(self, n):
        address, ty = self.address(n), self.integer(n)
        size = ty.bits // 8
        self.check_subobject(address, size)
        mode = "" if size == 1 else f".u{ty.bits}(nativeBig)"
        return f"{address.base}{mode}[{address.index()}]"

    def known_condition(self, n):
        if n["kind"] == "UnaryOperator" and n["opcode"] == "!":
            child = self.known_condition(n["inner"][0])
            return None if child is None else not child
        if not pointer_type(self.spelling(n)):
            return None
        while n["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            n = n["inner"][0]
        if n["kind"] != "DeclRefExpr" or n["referencedDecl"]["id"] not in self.pointers:
            raise ValueError("expected a bound nullable pointer")
        return self.pointers[n["referencedDecl"]["id"]] is not None

    def condition(self, n):
        present = self.known_condition(n)
        return str(int(present)) if present is not None else self.expression(n)

    def expression(self, n, bits=64):
        kind, children = n["kind"], n.get("inner", [])
        if kind == "DeclRefExpr":
            self.integer(n)
            return self.name_of(n["referencedDecl"])
        if kind in ("ArraySubscriptExpr", "MemberExpr") or kind == "UnaryOperator" and n["opcode"] == "*":
            read = self.access(n) + "?"
            ty = self.integer(n)
            return ty.convert(read) if ty.signed and bits > ty.bits else read
        if kind == "BinaryOperator" and n["opcode"] in ("/", "%"):
            a, b = (self.expression(c) for c in children)
            if not self.integer(children[0]).signed:
                return f"({a} {n['opcode']} {b})"
            self.uses_signed_divmod = True
            q, r = self.fresh("quotient"), self.fresh("remainder")
            self.emit(f"{q}, {r} = signed_divmod({a}, {b})?")
            return q if n["opcode"] == "/" else r
        if kind == "ConditionalOperator":
            condition, yes, no = children
            present = self.known_condition(condition)
            if present is not None:
                return self.expression(yes if present else no, bits)
            temp = self.fresh("selected")
            self.emit(f"let {temp}")
            self.emit("if " + self.expression(condition))
            self.indent += "  "
            self.emit(f"{temp} = " + self.expression(yes, bits))
            self.indent = self.indent[:-2]
            self.emit("else")
            self.indent += "  "
            self.emit(f"{temp} = " + self.expression(no, bits))
            self.indent = self.indent[:-2]
            return temp
        if kind == "BinaryOperator" and n["opcode"] in ("&&", "||"):
            conjunction = n["opcode"] == "&&"
            present = self.known_condition(children[0])
            if present is not None:
                if present != conjunction:
                    return str(int(present))
                return f"({self.condition(children[1])} != 0)"
            left = self.condition(children[0])
            temp = self.fresh("truth")
            self.emit(f"{temp} = {0 if conjunction else 1}")
            self.emit("if " + (left if conjunction else f"!({left})"))
            self.indent += "  "
            self.emit(f"{temp} = ({self.condition(children[1])} != 0)")
            self.indent = self.indent[:-2]
            return temp
        if kind == "UnaryOperator" and n["opcode"] in ("++", "--"):
            target = children[0]
            if target["kind"] != "DeclRefExpr":
                raise ValueError("expected a scalar local")
            name = self.name_of(target["referencedDecl"])
            temp = self.fresh("previous") if n["isPostfix"] else name
            if n["isPostfix"]:
                self.emit(f"{temp} = {name}")
            self.increment(target, n["opcode"])
            return temp
        return super().expression(n, bits)

    def change_pointer(self, left, op, amount):
        key = left["referencedDecl"]["id"]
        addr = self.address(left)
        self.emit(f"{addr.offset} = ({addr.offset} {op} {scaled(amount, self.pointee_size(left))})")
        self.pointers[key] = addr

    def increment(self, target, op):
        if target["kind"] != "DeclRefExpr":
            raise ValueError("increment requires a local variable")
        symbol = "+" if op == "++" else "-"
        if pointer_type(self.spelling(target)):
            self.change_pointer(target, symbol, "1")
        else:
            name = self.name_of(target["referencedDecl"])
            self.emit(f"{name} = " + self.integer(target).convert(f"({name} {symbol} 1)"))

    def block(self, node):
        self.indent += "  "
        before = len(self.lines)
        returned = self.statement(node)
        if len(self.lines) == before:
            self.emit("let " + self.fresh("unused"))
        self.indent = self.indent[:-2]
        return returned

    def statement(self, n):
        kind, items = n["kind"], n.get("inner", [])
        if kind == "NullStmt":
            return
        if kind == "CallExpr":
            name = self.call_target(n)
            if name in ("__builtin_memcpy", "__builtin___memcpy_chk") or (
                    name == "memcpy" and name in self.libc):
                self.copy_bytes(n, name.endswith("_chk"))
                return
        if kind == "ParenExpr":
            return self.statement(items[0])
        if kind == "CompoundStmt":
            for child in items:
                if self.statement(child):
                    return True
        elif kind == "DeclStmt":
            for v in items:
                if v["kind"] != "VarDecl" or v.get("storageClass"):
                    raise ValueError("expected an automatic local variable")
                name = self.fresh(v["name"])
                self.locals[v["id"]] = name
                init = v.get("inner", [])
                if pointer_type(self.spelling(v)):
                    if len(init) != 1:
                        raise ValueError("local pointer requires a view initializer")
                    addr = self.address(init[0])
                    pos = addr.offset
                    if v["id"] in self.changed or not pos.isdecimal():
                        pos = self.fresh(name + "Pos")
                        self.emit(f"{pos} = {addr.offset}")
                    origin = addr.start
                    if not origin.isdecimal():
                        origin = self.fresh(name + "Start")
                        self.emit(f"{origin} = {addr.start}")
                    self.pointers[v["id"]] = replace(addr, start=origin, offset=pos,
                                                     maximum=None if v["id"] in self.changed else addr.maximum)
                else:
                    self.integer(v)
                    if init:
                        self.emit(f"{name} = " + self.expression(init[0]))
                    else:
                        self.emit("let " + name)
        elif kind == "ReturnStmt":
            self.emit("return " + self.expression(items[0]) if items else "return")
            return True
        elif kind == "IfStmt":
            present = self.known_condition(items[0])
            if present is not None:
                if present:
                    return self.statement(items[1])
                elif len(items) == 3:
                    return self.statement(items[2])
                return
            self.emit("if " + self.expression(items[0]))
            yes_returns = self.block(items[1])
            if len(items) == 3:
                self.emit("else")
                no_returns = self.block(items[2])
                return yes_returns and no_returns
        elif kind in ("ForStmt", "WhileStmt"):
            if kind == "ForStmt":
                init, declaration, condition, step, body = items
                if declaration or not condition:
                    raise ValueError("expected a bounded loop with a condition")
                if init:
                    self.statement(init)
            else:
                condition, body = items
                step = {}
            begin = len(self.lines)
            test = self.condition(condition)
            emitted = self.lines[begin:]
            if emitted:
                self.lines[begin:] = []
                self.emit("while 1")
                self.lines += ["  " + s for s in emitted]
                self.emit("  if !(" + test + ")")
                self.emit("    break")
            else:
                self.emit("while " + test)
            returns = self.block(body)
            if step and not returns:
                self.block(step)
        elif kind == "DoStmt" and items[1].get("value") == "0":
            return self.statement(items[0])
        elif kind == "BinaryOperator" and n["opcode"] == ",":
            for child in items:
                self.statement(child)
        elif kind in ("BinaryOperator", "CompoundAssignOperator") and n["opcode"] in (
                "=", "+=", "-=", "*=", "^=", "|=", "&="):
            left, right = items
            op = n["opcode"]
            if pointer_type(self.spelling(left)):
                if left["kind"] != "DeclRefExpr" or op not in ("+=", "-="):
                    raise ValueError("unsupported pointer mutation")
                self.change_pointer(left, op[0], self.expression(right))
                return
            dest = self.name_of(left["referencedDecl"]) if left["kind"] == "DeclRefExpr" else self.access(left)
            rhs = self.expression(right)
            if op != "=":
                old = dest if left["kind"] == "DeclRefExpr" else dest + "?"
                rhs = self.integer(left).convert(f"({old} {op[0]} {rhs})")
            if left["kind"] != "DeclRefExpr":
                ty = self.integer(left)
                if ty.signed:
                    rhs = Integer(ty.bits, False).convert(rhs)
            self.emit(f"{dest} = {rhs}")
        elif kind == "UnaryOperator" and n["opcode"] in ("++", "--"):
            self.increment(items[0], n["opcode"])
        else:
            raise ValueError("unsupported statement " + kind)

    def render(self):
        args, views, positions = [], {}, []
        formals = [p for p in self.decl["inner"] if p["kind"] == "ParmVarDecl"]
        bindings = self.spec["views"]
        return_type = self.decl["type"]["qualType"].partition("(")[0].strip()
        if self.decl.get("variadic") or return_type != "void" and return_type not in self.types:
            raise ValueError("expected a fixed C signature with an integer or void result")
        pointer_names = {p["name"] for p in formals if pointer_type(self.spelling(p))}
        if set(bindings) != pointer_names:
            raise ValueError(f"provide bindings for exactly these C pointers: {sorted(pointer_names)}")
        for p in formals:
            name, key = p["name"], p["id"]
            pointee = pointer_type(self.spelling(p))
            if pointee is None:
                self.integer(p)
                formal = self.fresh(name)
                args.append(formal)
                self.locals[key] = formal
                if key in self.changed:
                    self.locals[key] = self.fresh(name + "Value")
                    self.emit(f"{self.locals[key]} = {formal}")
                continue
            binding = bindings[name]
            if binding is None:
                self.pointers[key] = None
                continue
            base, _, origin = binding.partition("@")
            if base not in views:
                if self.fresh(base) != base:
                    raise ValueError("view name collides with a scalar: " + base)
                args.append(base)
                views[base] = False
            views[base] |= not pointee.startswith("const ")
            if origin and origin not in positions:
                if self.fresh(origin) != origin:
                    raise ValueError("offset name collides with an argument: " + origin)
                positions.append(origin)
            pos = "0"
            if key in self.changed:
                pos = self.fresh(name + "Pos")
                self.emit(f"{pos} = 0")
            self.pointers[key] = Address(base, origin or "0", pos, maximum=None if key in self.changed else 0)
        names = [(("edit " + a + ":mutbytes") if views[a] else a + ":bytes") if a in views else a for a in args]
        outputs = [] if return_type == "void" else ["->", self.fresh("out")]
        self.statement(next(n for n in self.decl["inner"] if n["kind"] == "CompoundStmt"))
        return "\n".join([" ".join(["fn", self.spec["name"], *names, *positions, "nativeBig", *outputs]), *self.lines])


def lift_buffers(source, specs, clang, flags, *, output=None, stdlib=None):
    common = [clang, *flags, "-x", "c", "-fsyntax-only"]
    ast = json.loads(subprocess.check_output([*common, "-Xclang", "-ast-dump=json", source]))
    layouts = subprocess.check_output([*common, "-Xclang", "-fdump-record-layouts-complete",
                                        "-Xclang", "-fdump-record-layouts-simple", source], text=True)
    scalars = Module(ast, target_types(clang, flags), [], "lift_")
    builtins = {n["name"] for n in ast["inner"] if n["kind"] == "FunctionDecl"
                                  and n.get("name") not in scalars.definitions
                                  and any(a["kind"] == "BuiltinAttr" for a in n.get("inner", []))}
    if scalars.types["char"].bits != 8:
        raise ValueError("byte views require eight-bit C bytes")
    records = record_layouts(ast, layouts, scalars.types)
    bodies, needs_divmod = [], False
    for spec in specs:
        try:
            function = Function(scalars, records, builtins, scalars.definitions[spec["function"]], spec)
            bodies.append(function.render())
            needs_divmod |= function.uses_signed_divmod
        except (KeyError, ValueError) as e:
            raise ValueError(f"{spec['function']}: {e}") from None
    prelude = ""
    if needs_divmod:
        stdlib = Path(stdlib) if stdlib else Path(__file__).resolve().parents[4] / "core/std"
        helper = stdlib / "signed_divmod.vive"
        path = os.path.relpath(helper, Path(output).resolve().parent) if output else helper
        prelude = f"import {path}\n\n"
    return prelude + scalars.render() + "\n" + "\n\n".join(bodies) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("shapes", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--stdlib", type=Path)
    parser.add_argument("-I", action="append", default=[])
    parser.add_argument("--cflag", action="append", default=[])
    args = parser.parse_args()
    try:
        module = lift_buffers(args.source, json.loads(args.shapes.read_text()), args.clang,
                              ["-std=c11", *["-I" + i for i in args.I], *args.cflag],
                              output=args.output, stdlib=args.stdlib)
        if args.output:
            args.output.write_text(module)
        else:
            print(module, end="")
    except ValueError as error:
        parser.exit(1, str(error) + "\n")
