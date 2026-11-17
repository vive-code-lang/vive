"""Translate a closed group of pure C integer functions into ordinary Surface.

Clang resolves the target ABI, integer promotions, implicit conversions and
preprocessor choices. The resulting module is edited and built like any other
Surface source. The native build never needs this program or the original C.
"""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess


@dataclass(frozen=True)
class Integer:
    bits: int
    signed: bool

    def accepts(self, other):
        return self.signed == other.signed and self.bits >= other.bits or (
            self.signed and not other.signed and self.bits > other.bits)

    def convert(self, expression):
        if self.bits == 64:
            return expression
        if expression.isdecimal():
            value = int(expression) % (1 << self.bits)
            if self.signed and value >= 1 << (self.bits - 1):
                value -= 1 << self.bits
            return str(value % (1 << 64))
        if self.signed:
            return f"sext({expression}, {self.bits})"
        return f"({expression} & {hex((1 << self.bits) - 1)})"


def target_types(clang, flags):
    result = subprocess.check_output([clang, *flags, "-dM", "-E", "-x", "c", "-"],
                                     input="", text=True)
    fields = (line.split(None, 2) for line in result.splitlines())
    macros = {parts[1]: parts[2] for parts in fields if len(parts) == 3}
    bits = int(macros["__CHAR_BIT__"])
    widths = {"char": bits, **{name: bits * int(macros[f"__SIZEOF_{macro}__"])
                              for name, macro in (("short", "SHORT"), ("int", "INT"),
                                                  ("long", "LONG"), ("long long", "LONG_LONG"))}}
    table = {prefix + name: Integer(width, prefix != "unsigned ")
             for name, width in widths.items() for prefix in ("", "signed ", "unsigned ")
             if width in (8, 16, 32, 64)}
    table["char"] = Integer(bits, "__CHAR_UNSIGNED__" not in macros)
    return table


class IntegerExpressions:
    def __init__(self, types, resolve_call):
        self.types = types
        self.resolve_call = resolve_call

    @staticmethod
    def spelling(node):
        return node["type"].get("desugaredQualType", node["type"]["qualType"])

    def integer(self, node):
        spelling = self.spelling(node)
        try:
            return self.types[spelling.removeprefix("const ")]
        except KeyError:
            raise ValueError(f"unsupported C type {spelling}") from None

    def expression(self, n, bits=64):
        """Only extend a C value when the consumer observes its high bits."""
        kind = n["kind"]
        children = n.get("inner", [])
        ty = self.integer(n)
        low = min(ty.bits, bits)

        def extend(value):
            return ty.convert(value) if bits > ty.bits else value

        if kind == "IntegerLiteral":
            return n["value"]
        if kind == "DeclRefExpr" and n["referencedDecl"]["kind"] == "ParmVarDecl":
            return n["referencedDecl"]["name"]
        if kind == "ParenExpr":
            return self.expression(children[0], bits)
        if kind in ("ImplicitCastExpr", "CStyleCastExpr") and n["castKind"] in (
                "LValueToRValue", "IntegralCast", "NoOp"):
            if ty.bits == 64 or ty.accepts(self.integer(children[0])):
                return self.expression(children[0], bits)
            return extend(self.expression(children[0], low))
        if kind == "CallExpr":
            fn = children[0]
            if fn.get("castKind") != "FunctionToPointerDecay":
                raise ValueError("indirect call")
            decl = fn["inner"][0].get("referencedDecl", {})
            if decl.get("kind") != "FunctionDecl":
                raise ValueError("indirect call")
            target = self.resolve_call(decl["name"])
            args = ", ".join(self.expression(arg) for arg in children[1:])
            return f"{target}({args})?"
        op = n.get("opcode")
        if kind == "UnaryOperator":
            if op == "!":
                return f"({self.expression(children[0])} == 0)"
            if op == "+":
                return self.expression(children[0], bits)
            if op == "-":
                return extend(f"(0 - {self.expression(children[0], low)})")
            if op == "~":
                return extend(f"({self.expression(children[0], low)} ^ {hex((1 << low) - 1)})")
        if kind == "BinaryOperator" and op in ("<<", ">>", "+", "-", "*", "&", "|", "^",
                                                 "<", "<=", ">", ">=", "==", "!="):
            if op in ("<<", "+", "-", "*", "&", "|", "^"):
                l = self.expression(children[0], low)
                r = self.expression(children[1], 64 if op == "<<" else low)
                return extend(f"({l} {op} {r})")
            l, r = (self.expression(c) for c in children)
            lhs = self.integer(children[0])
            if op == ">>" and lhs.signed:
                return f"sar({l}, {r}, 64)"
            if op in ("<", "<=", ">", ">=") and lhs.signed:
                # Flipping the sign bit orders sign-extended words as unsigned.
                l, r = (hex(int(s) ^ (1 << 63)) if s.isdecimal()
                        else f"({s} ^ 0x8000000000000000)" for s in (l, r))
            return f"({l} {op} {r})"
        raise ValueError(f"unsupported {kind} {op or n.get('castKind', '')}".rstrip())


class Module(IntegerExpressions):
    def __init__(self, ast, integers, roots, prefix):
        declarations = ast["inner"]
        super().__init__(integers.copy(), self.reference)
        for n in declarations:
            if n["kind"] == "TypedefDecl" and n.get("type"):
                underlying = self.spelling(n)
                if underlying in self.types:
                    self.types[n["name"]] = self.types[underlying]
        self.definitions = {n["name"]: n for n in declarations if n["kind"] == "FunctionDecl"
                            and any(s["kind"] == "CompoundStmt" for s in n.get("inner", []))}
        self.roots = dict(roots)
        self.prefix = prefix
        self.bodies = {}
        self.visiting = set()

    def name(self, c_name):
        return self.prefix + self.roots.get(c_name, c_name)

    def reference(self, c_name):
        self.function(c_name)
        return self.name(c_name)

    def statement(self, n, indent="  "):
        children = n.get("inner", [])
        if n["kind"] == "CompoundStmt":
            return [line for child in children for line in self.statement(child, indent)]
        if n["kind"] == "ReturnStmt":
            expression = self.expression(children[0])
            return [indent + "return " + expression]
        if n["kind"] == "IfStmt":
            condition, yes, *no = children
            lines = [indent + "if " + self.expression(condition), *self.statement(yes, indent + "  ")]
            if no:
                lines += [indent + "else", *self.statement(no[0], indent + "  ")]
            return lines
        raise ValueError("unsupported statement " + n["kind"])

    def function(self, name):
        if name in self.bodies:
            return
        if name in self.visiting:
            raise ValueError(f"recursive call to {name}")
        if name not in self.definitions:
            raise ValueError(f"missing definition of {name}")
        self.visiting.add(name)
        node = self.definitions[name]
        if node.get("variadic"):
            raise ValueError(f"variadic function {name}")
        args = [n for n in node["inner"] if n["kind"] == "ParmVarDecl"]
        params = [n["name"] for n in args]
        try:
            for arg in args:
                self.integer(arg)
            return_name = node["type"]["qualType"].partition("(")[0].strip()
            if return_name not in self.types:
                raise ValueError(f"unsupported result type {return_name}")
            body = next(n for n in node["inner"] if n["kind"] == "CompoundStmt")
            statements = self.statement(body)
        except ValueError as e:
            raise ValueError(f"{name}: {e}") from None
        result = "out"
        while result in params:
            result += "_"
        visibility = "" if name in self.roots else "private "
        self.bodies[name] = [" ".join([visibility + "fn", self.name(name), *params, "->", result]),
                             *statements]
        self.visiting.remove(name)

    def render(self):
        for name in self.roots:
            self.function(name)
        names = [self.name(s) for s in self.bodies]
        if len(names) != len(set(names)):
            raise ValueError("two C functions map to the same Surface name")
        return "\n\n".join(["places: word\narithmetic wrapping",
                             *("\n".join(body) for body in self.bodies.values())]) + "\n"


def lift(header, roots, prefix, clang, flags):
    command = [clang, *flags, "-x", "c", "-fsyntax-only", "-Xclang", "-ast-dump=json", header]
    ast = json.loads(subprocess.check_output(command))
    return Module(ast, target_types(clang, flags), roots, prefix).render()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("header", type=Path)
    parser.add_argument("--root", required=True, action="append", metavar="C_NAME[=SURFACE_NAME]")
    parser.add_argument("--prefix", default="")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("-I", action="append", default=[], metavar="INCLUDE_PATH")
    parser.add_argument("--cflag", action="append", default=[])
    args = parser.parse_args()
    roots = [(v.partition("=")[0], v.partition("=")[2] or v) for v in args.root]
    try:
        print(lift(args.header, roots, args.prefix, args.clang,
                   ["-std=c11", *["-I" + s for s in args.I], *args.cflag]), end="")
    except ValueError as error:
        parser.exit(1, str(error) + "\n")
