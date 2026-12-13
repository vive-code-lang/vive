"""Bind a command-selected draft provider at the caller's source site."""


class Review(ValueError):
    pass


def references(src):
    """The checked callee and owner type can come from different files."""
    if not src.provider_plans:
        return
    tree = src.request({"operation": "migration"})["tree"]
    finalizers = {d["finalizer"]["text"] for d in tree["declarations"]
                  if d["kind"] == "resource" and d["finalizer"]}
    for name, plan in src.provider_plans.items():
        scope, _, member = name.rpartition(".")
        if scope and scope != tree["module"]["text"]:
            continue
        yield plan, "qualified", plan["callee"]
        if member in finalizers:
            # Only these word-collection closers have the same effects as
            # structural disposal on a fault. Check the original SDK binding.
            drops = {"vector_drop<word>": "owned_vector.vive", "deque_drop<word>": "deque_storage.vive"}
            if file := drops.get(plan["callee"]):
                origin = dict(src.bindings["origins"]).get(plan["callee"].partition("<")[0])
                plan["structuralDrop"] = origin == str(src.draft / "core/std" / file)
            owner = plan["formals"][plan["inputs"][0]]
            if owner["ty"]["kind"] == "nominal":
                yield plan, "resourceType", owner["type"]


def owners(resources, plans):
    """Keep each source identity even when its providers share storage."""
    declarations = {}
    for name, finish in resources.items():
        if plan := plans.get(finish):
            carrier = plan["formals"][plan["inputs"][0]]["type"]
            storage = plan.get("resourceType", carrier)
            if storage != name:
                kind = "opaque record" if plan.get("structuralDrop") else "resource"
                declarations[name] = f"{kind} {name} storage:{storage}"
    return declarations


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
        if fn.ty(ty) in fn.module.wrapped:
            if fn.checked["access"].get(name) == "take":
                args[i] = fn.fresh(name + "_storage")
                fn.emit(1, f"unpack {name} {args[i]}")
            else:
                args[i] = name + ".storage"
        elif plan["formals"][i]["type"] == "word":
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
            if ty in fn.module.wrapped:
                owned = fn.fresh("owned")
                fn.emit(2, f"{owned} := {ty}(move {value})")
                value = "move " + owned
            elif ty in fn.module.resources:
                value = "move " + value
            elif ty != plan["formals"][i]["type"]:
                fn.emit(2, "on fail")
                fn.emit(3, "fault()")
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
            if f.ty(f.module.functions[finish]["parameters"][0][1]) in f.module.wrapped:
                storage = f.fresh(owner + "_storage")
                f.emit(depth + 1, f"unpack {owner} {storage}")
                owner = storage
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
        f.emit(depth, "match " + f.match_subject(depth, expr))
        f.emit(depth + 1, f"Ok({value}) =>")
        mode = "move " if ty in f.module.resources else ""
        f.emit(depth + 2, f"{name} = {mode}{value}")
        f.emit(depth + 1, f"Err({code}) =>")
        self.error(depth + 2, code)
        if policy:
            finish = f.module.resources.get(ty)
            if finish not in f.module.plans:
                raise Review(f"bind the finalizer of {ty} to its provider")
            self.live = [*self.live, (name, finish, policy)]
            self.recovery(depth, self.live)
