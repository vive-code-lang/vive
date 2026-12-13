"""Bind a command-selected draft provider at the caller's source site."""
import json
import os


class Review(ValueError):
    pass


def rewrite(src):
    if not src.libraries:
        return
    imports = {row["path"]: row["alias"] for row in src.imports}
    exports = dict(src.bindings["exports"])
    origins = dict(src.bindings["origins"])
    delegated = {p["callee"] for p in src.provider_plans.values()}
    used = set(src.bindings["used"]) - delegated
    names = {t.text for t in src.tokens}
    lines = []
    for path in src.libraries:
        if path in imports:
            continue
        alias = "provider"
        while alias in names:
            alias += "_"
        names.add(alias)
        imports[path] = alias
        label = json.dumps(os.path.relpath(path, src.path.parent), ensure_ascii=False)
        selected = sorted(n for n in exports.get(path, ()) if n in used and
                          origins.get(n, path) == path)
        suffix = " (" + ", ".join(selected) + ")" if selected else ""
        lines.append(f"import {label} as {alias}{suffix}")
    for p in src.provider_plans.values():
        callee = p["callee"]
        alias = imports.get(origins.get(callee))
        if alias:
            p["qualified"] = alias + "." + callee
    if lines:
        if src.braced:
            end = next(t.end for t in src.tokens if t.text == ";")
            src.replace(end, end, "\n" + "\n".join(lines))
        else:
            start = src.tokens[0].start
            src.replace(start, start, "\n".join(lines) + "\n", order=-10)


def target(plan):
    if "qualified" not in plan:
        raise Review(f"import the provider of {plan['callee']} explicitly")
    return plan["qualified"]


def stored(fn, tag, value):
    args = fn.ty(fn.checked["result"]).removeprefix("Result")
    return f"Result.{tag}{args}({value})"


def wrapper(fn, plan):
    """Project each exit by its checked slot index, including returned inputs."""
    result = fn.checked["result"]
    if (not isinstance(result, dict) or "Result" not in result or plan["stored"] or
            plan.get("ownerViews") or plan.get("wordViews") or plan.get("resident")):
        raise Review(f"adapt the stored or borrowed results of {fn.name}")
    args = [None] * len(plan["formals"])
    for (name, ty), i in zip(fn.checked["parameters"], plan["inputs"]):
        if plan["formals"][i]["type"] == "word":
            saved = fn.fresh(name + "_arg")
            value = name if fn.ty(ty) == "word" else f"word({name})"
            fn.emit(1, f"{saved} := {value}")
            args[i] = saved
        else:
            args[i] = name
    for i, formal in enumerate(plan["formals"]):
        if args[i] is None:
            args[i] = fn.fresh(formal["name"])
    fn.emit(1, f"if try invoke {target(plan)}({', '.join(args)})")
    for tag, ty in zip(("Ok", "Err"), result["Result"]):
        if tag == "Err":
            fn.emit(1, "else")
        edge = plan[tag.lower()]
        ty = fn.ty(ty)
        if len(edge["outputs"]) == 1 and edge["singleton"] is None:
            i = edge["outputs"][0]
            value = args[i]
            if ty in fn.module.resources:
                value = "move " + value
            elif ty != plan["formals"][i]["type"]:
                value = f"{ty}({value})"
        elif not edge["outputs"] and edge["singleton"] is not None:
            value = str(edge["singleton"])
        else:
            raise Review(f"project the {tag} payload of {fn.name}")
        fn.emit(2, "return " + stored(fn, tag, value))


class Duties:
    """Carry an error through the live finalizers in reverse acquisition order."""
    def __init__(self, fn):
        self.fn = fn
        self.live = []

    def recovery(self, depth, live):
        f = self.fn
        if not live:
            f.emit(depth, "on fail fail")
            return
        f.emit(depth, "on fail")
        for owner, finish, _ in reversed(live):
            # A trap ignores every terminal output, even an invalid payload.
            plan = f.module.plans[finish]
            actual = [owner if p["entry"] else f.fresh(p["name"]) for p in plan["formals"]]
            f.emit(depth + 1, f"invoke {target(plan)}({', '.join(actual)}) either")
        f.emit(depth + 1, "fail")

    def error(self, depth, value):
        f = self.fn
        if self.live:
            ty = f.ty(f.checked["result"]["Result"][1])
            carry = f.fresh("cause")
            f.emit(depth, f"{carry}:{ty} := {value}")
            for i in reversed(range(len(self.live))):
                owner, finish, policy = self.live[i]
                self.recovery(depth, self.live[:i])
                call = f"{finish}(move {owner})?"
                if policy == "keep":
                    f.emit(depth, f"{f.fresh('settled')} := {call}")
                else:
                    after, code = f.fresh("updated"), f.fresh("issue")
                    f.emit(depth, f"let {after}:{ty}")
                    f.emit(depth, "match " + call)
                    f.emit(depth + 1, "Ok(_) =>")
                    f.emit(depth + 2, f"{after} = {carry}")
                    f.emit(depth + 1, f"Err({code}) =>")
                    f.emit(depth + 2, f"{after} = {code}")
                    carry = after
            value = carry
        f.emit(depth, "return " + stored(f, "Err", value))

    def bind(self, depth, name, expr, policy=None):
        f = self.fn
        value = f.fresh("value")
        code = f.fresh("issue")
        raw = f.expressions[expr["site"]["line"], expr["site"]["column"]]
        ty = f.ty(raw["Result"][0])
        if expr["kind"] == "call" and self.live:
            callee = f.module.functions.get(expr["name"]["text"], {})
            consumes = {arg["name"]["text"] for arg, (n, _) in zip(expr["args"], callee.get("parameters", ()))
                        if arg["kind"] == "name" and callee["access"].get(n) == "take"}
            if any(owner in consumes for owner, _, _ in self.live):
                if any(arg["kind"] != "name" for arg in expr["args"]):
                    raise Review("evaluate the other arguments before transferring this duty")
                self.live = [d for d in self.live if d[0] not in consumes]
                self.recovery(depth, self.live)
        f.emit(depth, f"let {name}:{ty}")
        subject = f.expr(expr)
        if expr["kind"] == "name" and all(f.ty(t) not in f.module.resources for t in raw["Result"]):
            # Matching consumes an alternative. A draft scalar projection leaves its source live.
            subject = f.fresh("stored")
            f.emit(depth, f"{subject} := {f.expr(expr)}")
        f.emit(depth, "match " + subject)
        f.emit(depth + 1, f"Ok({value}) =>")
        mode = "move " if ty in f.module.resources else ""
        f.emit(depth + 2, f"{name} = {mode}{value}")
        f.emit(depth + 1, f"Err({code}) =>")
        self.error(depth + 2, code)
        if policy:
            finish = f.module.resources[ty]
            if finish not in f.module.plans:
                raise Review(f"bind the finalizer of {ty} to its provider")
            self.live = [*self.live, (name, finish, policy)]
            self.recovery(depth, self.live)
