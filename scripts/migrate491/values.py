"""Translate draft value declarations with types supplied by the old checker."""
import re

from . import assignments, braced, providers
from .edits import fresh
from .providers import Review


def site(node):
    point = node.get("site", node)
    return point["line"], point["column"]


def place(arg, name):
    return {"kind": "name", "name": {"text": name}, "site": arg["site"]}


FULL_DOMAINS = {(0, 2**64 - 1): "word", (-(2**63), 2**63 - 1): "i64"}


def domain(decl):
    lo, hi = decl["low"], decl["high"]
    bounds = FULL_DOMAINS.get((lo, hi)) or (str(lo) if lo == hi else f"{lo}..={hi}")
    return f"domain {decl['name']['text']} = {bounds}"


def reference(ref):
    if ref["kind"] == "result":
        return {"Result": [ref["ok"]["text"], ref["err"]["text"]]}
    if ref["kind"] == "host":
        return {"host": ref["name"]["text"]}
    return ref["name"]["text"]


class Module:
    def __init__(self, report, signatures=()):
        tree = report["tree"]
        checked = report["checked"] or {}
        self.symbols = report.get("symbols", {})
        self.imports = {i["alias"]["text"]: i["path"]["text"] for i in tree["imports"]}
        self.prefixes = {}
        for alias in sorted(self.imports, key=lambda a: (len(a), a)):
            self.prefixes.setdefault(self.imports[alias], alias + ".")
        self.prefixes[tree["module"]["text"]] = ""
        self.functions = {self.lexical(n): f for n, f in checked.get("functions", {}).items()}
        # An authored variant body already constructs each logical alternative.
        # A mapped native export needs its physical exits preserved separately.
        self.value_bodies = {self.lexical(n) for n in report.get("bodies", ())}
        prefix = tree["module"]["text"] + "."
        self.value_bodies.difference_update(n.removeprefix(prefix) for n in report.get("exports", ()))
        self.plans = {self.lexical(n): p for n, p in report.get("providers", {}).items()}
        self.resources = {d["name"]["text"]: d["finalizer"]["text"]
                          for d in tree["declarations"] if d["kind"] == "resource" and d["finalizer"]}
        self.resources.update((self.lexical(ty), self.lexical(finish))
                              for ty, finish in report.get("terminals") or () if finish)
        self.owners = {self.lexical(n): held for n, held in (report.get("owners") or {}).items()}
        self.visible = {self.lexical(n) for n in report.get("visible") or ()}
        self.residents = {name: loan for name, p in self.plans.items() if (loan := p.get("resident"))}
        self.borrowed = {}
        for name, loan in self.residents.items():
            plan = self.plans[name]
            slot = plan["formals"][loan["output"]]["type"]
            storage = "&word" if slot == "ref<word>" else plan.get("resourceType", slot)
            self.borrowed[self.lexical(loan["role"])] = storage
        self.backing = {}
        for ty, finish in self.resources.items():
            if plan := self.plans.get(finish):
                storage = plan["formals"][plan["inputs"][0]]["type"]
                if storage.partition("<")[0] != ty.rpartition(".")[2]:
                    self.backing[ty] = plan.get("resourceType", storage)
        self.frames = {s["name"]: s for s in signatures if s["kind"] == "logical"}
        self.domains = {self.lexical(n): (int(lo), int(hi)) for n, (lo, hi) in checked.get("domains", {}).items()}
        self.products = {self.lexical(n): fields for n, fields in checked.get("records", {}).items()}
        self.tags = {self.lexical(n): dict(arms) for n, arms in checked.get("sums", {}).items()}
        self.projections = report.get("projections", set())
        self.value_bodies.update(self.projections)
        self.modes = {self.target(n): dict(modes) for n, modes in report.get("modes", {}).items()}
        # Pass a view of an iterator parent unchanged through helper calls.
        parent_types = {self.lexical(ty) for fn in self.functions.values() for label, ty in fn["parameters"]
                        if label in fn.get("origins", {}).values()}
        self.parents = {}
        for n, f in self.functions.items():
            modes = {label: f["access"].get(label) for label, _ in f["parameters"]}
            self.modes[n] = modes
            loan = self.residents.get(n)
            parents = {label: i for i, (label, ty) in enumerate(f["parameters"])
                       if modes[label] == "view" and isinstance(ty, str) and self.lexical(ty) in parent_types}
            if loan:
                i = loan["parentInput"]
                parents[f["parameters"][i][0]] = i
            self.parents[n] = parents
            if origin := f.get("template_instance"):
                self.modes.setdefault(self.lexical(origin["declaration"]), modes)
        self.workers = {}
        self.scalar_calls = {}
        self.needs_result = False

    def target(self, name):
        """Resolve any written alias to the spelling used in the checked tables."""
        root, dot, member = name.partition(".")
        if dot and root in self.imports:
            return self.prefixes[self.imports[root]] + member
        return name

    def lexical(self, name):
        if name in self.symbols:
            return self.symbols[name]
        qualifier, dot, member = name.rpartition(".")
        if dot and qualifier in self.prefixes:
            return self.prefixes[qualifier] + member
        return name

    def type(self, ty, mode="value", binders=(), *, checked=False):
        # Authored and displayed types use import aliases. Only the checker
        # qualifies its inferred types by module identity.
        if isinstance(ty, str) and ty.startswith("Result["):
            ty = {"Result": ty[7:-1].split(",")}
        if isinstance(ty, str) and ty.startswith("host "):
            ty = {"host": ty[5:]}
        if isinstance(ty, dict):
            if "host" in ty:
                return self.lexical(ty["host"]) if checked else ty["host"]
            self.needs_result = True
            args = (self.type(t, binders=binders, checked=checked) for t in ty["Result"])
            return "Result<" + ",".join(args) + ">"
        name = self.lexical(ty) if checked else ty
        if name in self.domains or name in self.products or name in self.tags or name in self.resources or name in binders:
            return name
        return {"Word": "word", "Bool": "bool", "Words": "span", "words": "span",
                "Bytes": "mutbytes" if mode == "edit" else "bytes"}.get(name, name)

    def signed(self, ty):
        return ty in ("i8", "i16", "i32", "i64") or self.domains.get(self.target(ty), (0,))[0] < 0

    def slot_value(self, value, original, destination, spelling=str):
        """Translate the draft's word representation at a value boundary."""
        if original == "word" and self.signed(destination):
            return f"{spelling(destination)}(i64.from_bits({value}))"
        if destination == "word" and self.signed(original):
            return f"i64({value}).bits"
        if destination == original:
            return value
        if destination == "bool":
            return f"range<0,1>({value}) != 0"
        return f"{spelling(destination)}({value})"

    def alternatives(self, ty):
        if isinstance(ty, str) and ty.startswith("Result["):
            ty = {"Result": ty[7:-1].split(",")}
        if isinstance(ty, dict):
            return {tag: [t] for tag, t in zip(("Ok", "Err"), ty.get("Result", ()))}
        return self.tags.get(self.lexical(ty), {})

    def owns(self, ty):
        if isinstance(ty, dict):
            return any(map(self.owns, ty.get("Result", ())))
        name = self.lexical(ty)
        if name in self.resources:
            return True
        if name in self.products:
            return any(self.owns(t) for _, t in self.products[name])
        return any(self.owns(t) for fields in self.alternatives(ty).values() for t in fields)

    def declaration(self, d, spawn, policy):
        name = d["name"]["text"]
        visibility = "pub " if d["public"] else ""
        match d["kind"]:
            case "domain":
                return visibility + domain(d)
            case "record":
                fields = [f"{f['name']['text']}:{self.type(reference(f['type']))}" for f in d["fields"]]
                derive = "" if self.owns(name) else " derive copy forget"
                return f"{visibility}record {name} {' '.join(fields)}{derive}"
            case "sum":
                arms = []
                for v in d["variants"]:
                    fields = "".join(f" field{i}:{self.type(reference(t))}" for i, t in enumerate(v["payload"]))
                    arms.append(v["tag"]["text"] + fields)
                derive = "" if self.owns(name) else " derive copy forget"
                return f"{visibility}variant {name} = {' | '.join(arms)}{derive}"
            case "resource" if name in self.borrowed:
                return f"{visibility}type {name} = {self.borrowed[name]}"
            case "resource" if self.resources.get(name) in self.plans:
                if name in self.backing:
                    # The bundled release worker drops the collection itself.
                    # Iterators and drains have separate consuming terminals.
                    drop = self.resources[name] == "release" and self.plans["release"].get("bundled")
                    kind = "opaque record" if drop else "resource"
                    return f"{visibility}{kind} {name} backing:{self.backing[name]}"
                ty = self.plans[self.resources[name]].get("resourceType", name)
                return "" if ty == name else f"{visibility}type {name} = {ty}"
            case "function" | "implements":
                return Function(self, d).render(visibility, spawn, policy)
            case _:
                raise Review(f"bind the {d['kind']} {name} to its provider explicitly")


def propagates(expr):
    if isinstance(expr, dict):
        return expr.get("kind") == "propagate" or any(map(propagates, expr.values()))
    return isinstance(expr, list) and any(map(propagates, expr))


class Function:
    def __init__(self, module, decl, destination=None):
        self.module, self.decl = module, decl
        self.destination = destination
        self.name = decl["name"]["text"]
        self.worker = module.workers.get(self.name)
        self.calls = {k: label for k, (label, _) in self.worker.callees.items()} if self.worker else {}
        self.binders = [t["text"] for t in decl.get("type_parameters", ())]
        self.checked = module.functions.get(self.name, {})
        self.expressions = {site(e): e["type"] for e in self.checked.get("expressions", ())}
        self.views = {n: n for n in module.parents.get(self.name, ())}
        self.lines = []
        self.names = set(module.names)
        self.duties = providers.Duties(self)

    def fresh(self, name):
        return fresh(self.names, name)

    def emit(self, depth, text):
        self.lines.append("  " * depth + text)

    def ty(self, typ, mode="value", *, checked=True):
        return self.module.type(typ, mode, self.binders, checked=checked)

    def expr_type(self, e):
        raw = self.expressions.get(site(e))
        return self.ty(raw) if raw is not None else None

    def lane(self, e):
        # The draft checker requires full unsigned words throughout a lane
        # expression. Keep intermediate results raw and the width literal.
        if e["kind"] == "call" and e["name"]["text"].startswith("lane."):
            return e["name"]["text"] + "(" + ", ".join(map(self.lane, e["args"])) + ")"
        arg = self.expr(e)
        return f"word({arg})" if e["kind"] != "literal" and self.expr_type(e) in self.module.domains else arg

    def modes(self, e):
        m = self.module
        key = m.target(e["name"]["text"])
        raw = self.expressions.get(site(e))
        if key in m.products:
            fields = [ty for _, ty in m.products[key]]
        elif raw and key in (arms := m.alternatives(raw)):
            fields = arms[key]
        else:
            return list(m.modes.get(key, {}).values())
        return ["take" if m.owns(ty) else None for ty in fields]

    def call(self, e):
        m = self.module
        name = e["name"]["text"]
        key = m.target(name)
        result = self.expr_type(e)
        if op := m.scalar_calls.get(name):
            args = [self.expr(arg, nested=True) for arg in e["args"]]
            if op == "valid":
                return f"{m.validator}({args[0]})?"
            if op in ("min", "max"):
                return f"{op}({', '.join(args)})"
            if op == "within":
                return f"({args[0]} in {args[1]}..={args[2]})"
            return f"({args[0]} {'<' if op == 'less' else '=='} {args[1]})"
        if name.startswith("lane.") and "lane" not in m.imports:
            call = self.lane(e)
            return f"{result}({call})" if result in m.domains else call
        args = [self.expr(arg) for arg in e["args"]]
        tags = m.tags.get(result, ())
        suffix = ""
        if result and result.startswith("Result<") and name in ("Ok", "Err"):
            name = "Result." + name + result[6:]
        elif name in tags:
            name = result + "." + name
        elif key in m.residents:
            # The match selects success or refusal of the loan directly.
            suffix = ""
        elif key in m.projections:
            suffix = "?"
        elif name in m.frames and key not in m.plans:
            fn = m.frames[name]
            for pos, param in enumerate(fn["parameters"]):
                mode, typ = param["mode"], param["type"]
                if mode in ("edit", "take"):
                    args[pos] = ("edit " if mode == "edit" else "move ") + args[pos]
                elif typ == "word" and self.expr_type(e["args"][pos]) in m.domains:
                    args[pos] = f"word({args[pos]})"
            call = f"{name}({', '.join(args)})?"
            return f"{result}({call})" if result in m.domains else call
        elif key in m.modes:
            suffix = "?"
        elif key in m.domains or name in self.binders or name == "Word":
            name = self.ty(name, checked=False)
        elif key.rpartition(".")[0] in m.tags or key in m.products:
            pass
        elif name not in {"word", "bool", "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"}:
            raise Review(f"identify the checked target of {name}")
        for i in m.parents.get(key, {}).values():
            args[i] = self.views.get(args[i], "&" + args[i])
        for pos, mode in enumerate(self.modes(e)):
            if mode in ("edit", "take"):
                args[pos] = ("edit " if mode == "edit" else "move ") + args[pos]
        name = self.calls.get(key, name)
        if name in {"min", "max", "clz", "ctz", "sext", "sar", "mulhi", "sqrt", "fma", "static", "maskof", "nameof"}:
            name = f"`{name}`"
        return f"{name}({', '.join(args)}){suffix}"

    def operator(self, e, nested):
        op = e["op"]["text"]
        ty = self.expr_type(e)
        limits = self.module.domains.get(ty) if op in ("~", "&", "|", "^", "<<", ">>") else None
        # The draft evaluates each operation at 64 bits, then checks the
        # result against the declared interval before it becomes an operand.
        widen = limits is not None and limits not in FULL_DOMAINS

        def operand(key):
            arg = e[key]
            if not widen or (key == "rhs" and (op in ("<<", ">>") or arg["kind"] == "literal")):
                return self.expr(arg, nested=True)
            carrier = "i64" if limits[0] < 0 else "word"
            return f"{carrier}({self.expr(arg)})"

        if e["kind"] == "unary":
            text = op + operand("arg")
        else:
            text = f"{operand('lhs')} {op} {operand('rhs')}"
            if nested and not widen:
                return f"({text})"
        return f"{ty}({text})" if widen else text

    def save(self, depth, arg):
        name = self.fresh("operand")
        self.value(depth, f"{name}:{self.expr_type(arg)} := ", arg)
        return place(arg, name)

    def edit_window(self, depth, e):
        # The later operand can edit the same root. Check bounds now and
        # lend the window only when entering the callee.
        def bound(arg):
            return arg if arg["kind"] in ("name", "literal") else self.save(depth, arg)

        first, stop = bound(e["first"]), bound(e["stop"])
        a, b = self.expr(first), self.expr(stop)
        self.emit(depth, f"guard word({b}) in word({a})..={self.expr(e['root'])}.len")
        return dict(e, first=first, stop=stop)

    def extract(self, depth, e):
        """Project stored Results before an expression, preserving evaluation order."""
        if not propagates(e):
            return e

        def ordered(args, modes=()):
            last = max(i for i, arg in enumerate(args) if propagates(arg))
            for i, arg in enumerate(args):
                arg = self.extract(depth, arg)
                if i < last and arg["kind"] not in ("name", "literal", "boolean"):
                    if arg["kind"] == "window" and i < len(modes) and modes[i] == "edit":
                        arg = self.edit_window(depth, arg)
                    else:
                        arg = self.save(depth, arg)
                yield arg

        match e["kind"]:
            case "propagate":
                name = self.fresh("unwrapped")
                self.duties.bind(depth, name, self.extract(depth, e["arg"]))
                return place(e, name)
            case "call":
                return dict(e, args=list(ordered(e["args"], self.modes(e))))
            case "window":
                root, first, stop = ordered([e["root"], e["first"], e["stop"]])
                return dict(e, root=root, first=first, stop=stop)
            case "binary":
                op = e["op"]["text"]
                if op in ("&&", "||") and propagates(e["rhs"]):
                    lhs = self.save(depth, self.extract(depth, e["lhs"]))
                    label = self.expr(lhs)
                    self.emit(depth, "if " + ("!" if op == "||" else "") + label)
                    self.value(depth + 1, label + " = ", e["rhs"])
                    return lhs
                lhs, rhs = ordered([e["lhs"], e["rhs"]])
                return dict(e, lhs=lhs, rhs=rhs)
            case "unary":
                return dict(e, arg=self.extract(depth, e["arg"]))
            case _:
                raise Review(f"preserve evaluation of {e['kind']} at {site(e)}")

    def expr(self, e, nested=False):
        match e["kind"]:
            case "literal" | "boolean":
                return str(e["value"]).lower()
            case "name":
                return e["name"]["text"]
            case "field":
                if self.module.borrowed.get(self.expr_type(e["root"])) == "&word":
                    return f"{self.expr_type(e)}({self.expr(e['root'])})"
                field = self.expr(e["root"]) + "." + e["name"]["text"]
                ty = self.expr_type(e)
                if e["name"]["text"] == "len" and ty in self.module.domains:
                    return f"{ty}({field})"
                return field
            case "binary" | "unary":
                return self.operator(e, nested)
            case "call":
                return self.call(e)
            case "await":
                return self.expr(e["arg"])
            case "window":
                return f"{self.expr(e['root'])}[{self.expr(e['first'])}..{self.expr(e['stop'])}]"
            case "index":
                root = self.expr(e["root"])
                byte = "@" if re.search(r"\.u(16|32|64)(be|le)$", root) else ""
                read = f"{root}[{byte}{self.expr(e['position'])}]"
                ty = self.expr_type(e)
                return f"{ty}({read})" if ty in self.module.domains else read
            case _:
                raise Review(f"preserve evaluation of {e['kind']} at {site(e)}")

    @staticmethod
    def pattern(a, exits=False):
        names = ", ".join(n["text"] for n in a["names"])
        tag = a["tag"]["text"]
        return (tag.lower() if exits else tag) + (f"({names})" if names else "")

    def match_subject(self, depth, expr):
        subject = self.expr(self.extract(depth, expr))
        raw = self.expressions.get(site(expr))
        if expr["kind"] == "name" and raw and not self.module.owns(raw):
            # The draft left a copyable subject available to later reads.
            saved = self.fresh("stored")
            self.emit(depth, f"{saved} := {subject}")
            return saved
        return subject

    def tag(self, depth, value):
        enum = self.expr_type(value).split("<", 1)[0]
        subject = self.expr(self.extract(depth, value))
        if value["kind"] != "name":
            subject = f"({subject})"
        return subject + ".tag", enum

    def pattern_bind(self, depth, s, rest):
        """The failure branch transfers control before the new names enter scope."""
        value, tag = s["value"], s["tag"]["text"]
        names = [n["text"] for n in s["names"] if n["text"] != "_"]
        if not names or not rest:
            subject, enum = self.tag(depth, value)
            self.emit(depth, f"if {subject} != {enum}::{tag}")
            self.statements(depth + 1, s["failure"])
            return False
        ty = self.expr_type(value)
        if ty and ty.startswith("Result<"):
            arities = {"Ok": 1, "Err": 1}
        elif ty in self.module.tags:
            arities = {k: len(v) for k, v in self.module.tags[ty].items()}
        else:
            raise Review(f"identify the alternatives of {tag}")
        subject = self.match_subject(depth, value)
        single = len(names) == 1 and not self.module.owns(self.expressions[site(value)])
        if single:
            self.emit(depth, f"{names[0]} := match {subject}")
            self.emit(depth + 1, self.pattern(s) + " => " + names[0])
        else:
            self.emit(depth, "match " + subject)
            self.emit(depth + 1, self.pattern(s) + " =>")
            self.statements(depth + 2, rest)
        for other, arity in arities.items():
            if other != tag:
                fields = "(" + ", ".join(["_"] * arity) + ")" if arity else ""
                self.emit(depth + 1, other + fields + " =>")
                self.statements(depth + 2, s["failure"])
        return not single

    def value(self, depth, prefix, e, *, byte=False):
        if e["kind"] == "matchValue":
            if prefix.endswith(" := "):
                place = prefix.removesuffix(" := ")
                self.emit(depth, "let " + place)
                prefix = place.partition(":")[0] + " = "
            self.emit(depth, "match " + self.match_subject(depth, e["value"]))
            for arm in e["arms"]:
                self.emit(depth + 1, self.pattern(arm) + " =>")
                self.value(depth + 2, prefix, arm["value"], byte=byte)
        elif (prefix == "return " and self.duties.live and e["kind"] == "call" and
              e["name"]["text"] == "Err"):
            self.duties.error(depth, self.expr(self.extract(depth, e["args"][0])))
        else:
            value = self.extract(depth, e)
            text = self.expr(value)
            if value["kind"] == "name" and self.module.owns(self.expressions.get(site(value), "")):
                text = "move " + text
            if byte and self.expr_type(e) in self.module.domains:
                text = f"word({text})"
            self.emit(depth, prefix + text)

    def scope(self, depth, body):
        self.emit(depth, "scope")
        children = []
        first = 0
        for s in body:
            match s:
                case {"kind": "bind", "name": name, "value":
                      {"kind": "propagate", "arg": {"kind": "spawn", "body": [{"value": call}]}}}:
                    ticket = self.fresh(name["text"] + "_task")
                    children.append((name["text"], ticket))
                    self.emit(depth + 1, f"{ticket} := spawn {self.call(call)}")
                case {"kind": "bind", "name": name, "value": call} if site(name) in self.module.foregrounds:
                    self.emit(depth + 1, f"{name['text']} := foreground {self.call(call)}")
                case _:
                    break
            first += 1
        # A checked calculation may refuse before the last draft await.
        # Bind the already joined results before entering that continuation.
        for name, ticket in children:
            self.emit(depth + 1, f"{name} := await {ticket}")
        self.statements(depth + 1, body[first:])
        self.emit(depth, "else")
        self.emit(depth + 1, "return " + providers.stored(self, "Err", "0"))

    def match(self, depth, value, arms):
        m = self.module
        loan = m.residents.get(m.target(value["name"]["text"])) if value["kind"] == "call" else None
        active = [a for a in arms if a["body"]]
        parent, enum = None, None
        named = loan and m.borrowed[m.lexical(loan["role"])] != "&word"
        if loan:
            if named:
                # A named iterator and all its steps need the exact same view.
                arg = self.expr(value["args"][loan["parentInput"]])
                if arg not in self.views:
                    parent = arg
                    view = self.fresh("loan")
                    self.emit(depth, "scope")
                    depth += 1
                    self.emit(depth, f"using {view} := &{arg}")
                    self.views[parent] = view
            subject = "try " + self.match_subject(depth, value)
        elif active and len(active) < len(arms) and all(n["text"] == "_" for a in active for n in a["names"]):
            # An unmatched scalar tag falls through.
            subject, enum = self.tag(depth, value)
            arms = active
        else:
            subject = self.match_subject(depth, value)
        self.emit(depth, "match " + subject)
        after = None
        for arm in arms:
            tag = arm["tag"]["text"]
            pattern = enum + "::" + tag if enum else self.pattern(arm, exits=bool(loan))
            child = None
            if named and tag == "Ok":
                child = arm["names"][0]["text"]
                if child == "_":
                    child = self.fresh("cursor")
                    pattern = f"ok({child})"
            if child or arm["body"]:
                self.emit(depth + 1, pattern + " =>")
                if child:
                    self.emit(depth + 2, f"using {child}")
                self.statements(depth + 2, arm["body"])
            else:
                after = after or self.fresh("resume")
                self.emit(depth + 1, f"{pattern} => goto {after}")
        if after:
            self.emit(depth, after + ":")
        if parent:
            del self.views[parent]

    def direct_return(self, calls):
        """Render a single returned expression with the selected callees."""
        entry = Function(self.module, self.decl, self.destination)
        entry.calls = calls
        entry.statements(1, self.decl["body"]["statements"])
        result, = entry.lines
        return result.removeprefix("  return ")

    def statements(self, depth, body):
        incoming = self.duties.live
        for position, s in enumerate(body):
            value = self.duties.prepare(depth, s.get("value"), site(s))
            name = s.get("name", {}).get("text")
            match s["kind"]:
                case "scope":
                    self.scope(depth, s["body"])
                case "ret":
                    if value is None:
                        self.emit(depth, "fail")
                    elif self.destination:
                        self.value(depth, self.destination + " = ", value)
                        self.emit(depth, "return")
                    else:
                        self.value(depth, "return ", value)
                case "bind":
                    if value["kind"] == "propagate":
                        self.duties.bind(depth, name, self.extract(depth, value["arg"]))
                        continue
                    annotation = s["annotation"]
                    ty = self.ty(annotation["text"], checked=False) if annotation else self.expr_type(value)
                    if ty:
                        name += ":" + ty
                    self.value(depth, name + " := ", value)
                case "capture":
                    self.emit(depth, f"{name} := {self.expr(value)}")
                case "using":
                    self.duties.bind(depth, name, value, s["policy"]["text"])
                case "assign":
                    self.value(depth, name + " = ", value)
                case "assignField":
                    self.value(depth, f"{name}.{s['field']['text']} = ", value)
                case "store":
                    self.value(depth, f"{name}[{self.expr(s['index'])}] = ", value, byte=True)
                case "branch":
                    self.emit(depth, "if " + self.expr(self.extract(depth, s["condition"])))
                    self.statements(depth + 1, s["yes"])
                    if s["no"]:
                        self.emit(depth, "else")
                        self.statements(depth + 1, s["no"])
                case "loop":
                    self.emit(depth, "while " + self.expr(s["condition"]))
                    self.statements(depth + 1, s["body"])
                case "count":
                    bound = self.expr(s["bound"])
                    ty = self.expr_type(s["bound"])
                    if ty in self.module.domains:
                        index = self.fresh(name + "_index")
                        self.emit(depth, f"for {index} in 0..word({bound})")
                        self.emit(depth + 1, f"{name} := {ty}({index})")
                    else:
                        self.emit(depth, f"for {name} in 0..{bound}")
                    self.statements(depth + 1, s["body"])
                case "transfer":
                    self.emit(depth, s["token"]["text"])
                case "match":
                    self.match(depth, value, s["arms"])
                case "patternBind":
                    if self.pattern_bind(depth, s, body[position + 1:]):
                        break
                case "unpack":
                    if self.module.owns(self.expressions[site(value)]):
                        if value["kind"] != "name":
                            value = self.save(depth, value)
                        outputs = [n["text"] if n["text"] != "_" else self.fresh("field") for n in s["names"]]
                        self.emit(depth, f"unpack {self.expr(value)} " + " ".join(outputs))
                        continue
                    subject = self.fresh("parts")
                    fields = self.module.products[self.expr_type(value)]
                    self.value(depth, subject + " := ", value)
                    for entry, (field, _) in zip(s["names"], fields, strict=True):
                        if entry["text"] != "_":
                            self.emit(depth, f"{entry['text']} := {subject}.{field}")
                case _:
                    raise Review(f"translate {s['kind']} at {site(s)}")
        self.duties.live = incoming

    def render(self, visibility, spawn, policy):
        d, f = self.decl, self.checked
        slot = None
        if d["kind"] == "implements":
            labels = ", ".join(t["text"] for t in d["params"])
            header = f"implements {self.name}({labels})"
        else:
            in_types = dict(f.get("parameters", ()))
            declared = {p["name"]["text"]: p for p in d["params"]}
            params = []
            loan = self.module.residents.get(self.name)
            for label in declared or in_types:
                param = declared.get(label, {})
                ref = param.get("type")
                ty = reference(ref) if ref else in_types.get(label)
                if ty is None:
                    raise Review(f"supply a type for {label} in {self.name}")
                mode = param.get("mode") or f["access"].get(label, "value")
                prefix = "val " if mode == "value" else mode + " "
                ty = self.ty(ty, mode, checked=not ref)
                if origin := f.get("origins", {}).get(label):
                    ty += "@" + origin
                params.append(f"{label}:&{ty}" if label in self.views else f"{prefix}{label}:{ty}")
            types = "<" + ",".join(t + ":integer" for t in self.binders) + ">" if self.binders else ""
            result = reference(d["result"]) if d["result"] else f.get("result")
            if result is None or (d["exits"] and self.name not in self.module.value_bodies):
                raise Review(f"preserve the exit mapping of {self.name}")
            header = f"{visibility}fn {self.name}{types}{policy}({', '.join(params)})"
            if loan:
                parent = f["parameters"][loan["parentInput"]][0]
                cell, code = map(self.ty, f["result"]["Result"])
                slot = self.fresh("resident")
                header += f" -> {slot}:{cell}@{parent} ! {self.fresh('issue')}:{code}"
            else:
                header += ":" + self.ty(result, checked=not d["result"])
            if visibility and (spawn or "spawn" in f.get("effects", ())):
                header += " !{spawn}"
        self.emit(0, header)
        if self.name in self.module.plans:
            providers.wrapper(self, self.module.plans[self.name], slot)
            return "\n".join(self.lines)
        match d["body"]["kind"]:
            case "signature":
                pass
            case "forwarding":
                target = d["body"]["target"]["text"]
                moves = {name: "move " + name for name, mode in f["access"].items() if mode == "take"}
                args = [".."] if len(f["parameters"]) > len(moves) else []
                fixed = {b["formal"]["text"]: self.expr(b["value"]) for b in d["body"]["bindings"]}
                fixed.update(moves)
                formals = self.module.modes[self.module.target(target)]
                args.extend(label + ": " + fixed[label] for label in formals if label in fixed)
                return f"{header} => {target}({', '.join(args)})?"
            case "statements":
                self.statements(1, d["body"]["statements"])
                if self.worker:
                    return self.worker.render(header, list(declared or in_types), self.lines[1:], self.direct_return)
            case _:
                raise Review(f"bind {self.name} to its checked implementation")
        return "\n".join(self.lines)


def prepare(src):
    report = src.request({"operation": "migration"})
    report["providers"] = src.provider_plans
    module = Module(report, src.signatures)
    module.names = {t.text for t in src.tokens}
    module.scalar_calls = src.scalar_calls
    if "valid" in module.scalar_calls.values():
        module.validator = fresh(module.names, "utf8_valid")
        worker = src.qualifiers["std.utf8"] + ".utf8_validate"
        src.replace(len(src.text), len(src.text),
                    f"\nfn {module.validator}(input:bytes):bool\n"
                    f"  if try invoke {worker}(input, count, error) return true\n"
                    "  return false\n")
    module.foregrounds = {tuple(point) for point in src.trace("foreground")}
    decls = {src.offset(*site(d["span"][0])): d for d in report["tree"]["declarations"]}
    functions = {i for i, d in decls.items() if d["kind"] == "function"}
    # Packages ran the checked slot workers, even for value declarations.
    standalone = set() if hasattr(src, "manifest") else functions
    traps = {i for i in standalone if decls[i]["body"]["kind"] == "statements"
             and not any(held for _, held in module.owners.get(decls[i]["name"]["text"], ()))
             and f"{src.path}:{src.position(i)[0]}" not in src.refusals}
    module.decls = decls
    module.traps = traps
    module.default = min(traps) if traps and functions == traps and not report["frames"] else None
    return module


def rewrite(src, module):
    assignments.initializers(src, braced.statements(src.tokens))
    report = src.request({"operation": "migration"})
    for ts in braced.declarations(src.tokens):
        start, end = ts[0].start, ts[-1].end
        braced.align_declaration(src, start)
        if ts[0].text == "module" or [t.text for t in ts[:2]] == ["frame", "module"]:
            name = src.path.stem if src.adapter else report["tree"]["module"]["text"]
            name = getattr(src, "module_prefix", name).removesuffix(".")
            header = "module " + name if name else ""
            src.replace(start, end, lambda _: header +
                        ("\nimport std.result (Result)" if module.needs_result else ""))
        elif d := module.decls.get(start):
            try:
                policy = " [trap]" if start in module.traps and module.default is None else ""
                text = module.declaration(d, f"{src.path}:{ts[0].line}" in src.spawn, policy)
            except Review as exc:
                src.review(start, str(exc))
            else:
                if start == module.default:
                    text = "arithmetic trap\n" + text
                src.replace(start, end, braced.comments(src, ts) + text)
        else:
            braced.rewrite(src, ts, report["frames"])
    return ("result",) if module.needs_result else ()
