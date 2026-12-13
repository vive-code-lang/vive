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
            owner = plan["formals"][plan["inputs"][0]]
            if owner["ty"]["kind"] == "nominal":
                yield plan, "resourceType", owner["type"]


def target(plan):
    if "qualified" not in plan:
        raise Review(f"import the provider of {plan['callee']} explicitly")
    return plan["qualified"]


def stored(fn, tag, value):
    name, opening, parameters = fn.ty(fn.checked["result"]).partition("<")
    return f"{name}.{tag}{opening}{parameters}({value})"


def payload(fn, plan, args, tag, fields):
    """Exit slots follow constructor order. A singleton needs no word slot."""
    edge = plan[tag.lower()]
    types = list(map(fn.ty, fields))
    slots = iter(edge["outputs"])
    singleton = edge["singleton"]
    if len(edge["outputs"]) + (singleton is not None) != len(types):
        raise Review(f"project the {tag} payload of {fn.name}")
    values, live, checks = [], [], []
    for ty in types:
        if singleton is not None and ty not in fn.module.resources:
            values.append(str(singleton))
            continue
        i = next(slots)
        value = args[i]
        if ty in fn.module.resources:
            if ty in fn.module.backing:
                owner = fn.fresh("owner")
                fn.emit(2, f"{owner} := {ty}(move {value})")
                value = owner
            live.append((value, fn.module.resources[ty], None))
            value = "move " + value
        elif ty != plan["formals"][i]["type"]:
            value = fn.module.slot_value(value, plan["formals"][i]["type"], ty)
            checks.append(len(values))
        values.append(value)
    # A returned owner still needs settlement if checking its sibling refuses.
    if live and checks:
        fn.duties.recovery(2, live)
        for index in checks:
            name = fn.fresh("field")
            fn.emit(2, f"{name} := {values[index]}")
            values[index] = name
        fn.emit(2, "on fail fail")
    return ", ".join(values)


def wrapper(fn, plan):
    """Project each exit by its checked slot index, including returned inputs."""
    result = fn.checked["result"]
    if isinstance(result, dict) and "Result" in result:
        arms = {"Ok": [result["Result"][0]], "Err": [result["Result"][1]]}
    else:
        arms = fn.module.tags.get(fn.ty(result), {})
    if (arms.keys() != {"Ok", "Err"} or plan["stored"] or
            plan.get("wordViews") or plan.get("resident")):
        raise Review(f"adapt the stored or borrowed results of {fn.name}")
    args = [None] * len(plan["formals"])
    for (name, ty), i in zip(fn.checked["parameters"], plan["inputs"]):
        wrapped = fn.ty(ty) in fn.module.backing
        if i in plan.get("ownerViews", ()):
            args[i] = "&" + name + (".backing" if wrapped else "")
        elif wrapped:
            if fn.checked["access"].get(name) == "take":
                args[i] = fn.fresh(name + "_backing")
                fn.emit(1, f"unpack {name} {args[i]}")
            else:
                args[i] = name + ".backing"
        elif plan["formals"][i]["type"] == "word":
            saved = fn.fresh(name + "_arg")
            value = fn.module.slot_value(name, fn.ty(ty), "word")
            fn.emit(1, f"{saved} := {value}")
            args[i] = saved
        else:
            args[i] = name
    for i, formal in enumerate(plan["formals"]):
        if args[i] is None:
            args[i] = fn.fresh(formal["name"])
    fn.emit(1, f"if try invoke {target(plan)}({', '.join(args)})")
    for tag in ("Ok", "Err"):
        if tag == "Err":
            fn.emit(1, "else")
        fn.emit(2, "return " + stored(fn, tag, payload(fn, plan, args, tag, arms[tag])))


class Duties:
    """Carry an error through the live finalizers in reverse acquisition order."""
    def __init__(self, fn):
        self.fn = fn
        self.live = []
        self.entries = {tuple(site): [(n, fn.module.lexical(end), policy) for n, (end, policy) in held]
                        for site, held in fn.module.owners.get(fn.name, ())}

    def track(self, depth, live):
        if live != self.live:
            self.live = live
            self.recovery(depth, live)

    def arguments(self, expr):
        target = self.fn.module.target(expr["name"]["text"])
        modes = self.fn.module.modes.get(target, {})
        return list(zip(expr["args"], modes.values()))

    def transfers(self, arg, mode, owners):
        if arg["kind"] == "name":
            return mode == "take" and arg["name"]["text"] in owners
        return arg["kind"] == "call" and any(
            self.transfers(a, m, owners) for a, m in self.arguments(arg))

    def prepare(self, depth, expr, site=None):
        live = self.entries.get(site, self.live)
        if live and expr and expr["kind"] == "call":
            written = self.arguments(expr)
            consumed = {arg["name"]["text"] for arg, mode in written
                        if arg["kind"] == "name" and mode == "take"}
            owners = {n for n, _, _ in live}
            if any(self.transfers(arg, mode, owners) for arg, mode in written):
                # Evaluation may refuse while the caller still holds every
                # owner. Snapshot earlier values in written order as well.
                last = max((i for i, (arg, _) in enumerate(written)
                            if arg["kind"] not in ("name", "literal", "boolean")), default=-1)
                if last >= 0:
                    self.track(depth, live)
                    args = list(expr["args"])
                    for i, (arg, mode) in enumerate(written[:last + 1]):
                        if mode in ("take", "edit", "view"):
                            if arg["kind"] != "name":
                                raise Review("name the place before transferring this duty")
                        elif arg["kind"] not in ("literal", "boolean"):
                            args[i] = self.fn.save(depth, self.prepare(depth, arg))
                    expr = dict(expr, args=args)
                    live = self.live
                live = [d for d in live if d[0] not in consumed]
        self.track(depth, live)
        return expr

    def recovery(self, depth, live):
        f = self.fn
        if not live:
            f.emit(depth, "on fail fail")
            return
        f.emit(depth, "on fail")
        for owner, finish, _ in reversed(live):
            # A trap ignores every terminal output, even an invalid payload.
            plan = f.module.plans[finish]
            ty = f.module.functions[finish]["parameters"][0][1]
            if f.ty(ty) in f.module.backing or "qualified" not in plan:
                # Unpacking belongs to the defining module. Look for the
                # same checked terminal under a public name in its caller.
                if "." in finish and finish not in f.module.visible:
                    visible = [n for n, p in f.module.plans.items()
                               if n in f.module.visible and p == plan and f.module.functions[n]["parameters"][0][1] == ty]
                    if not visible:
                        raise Review(f"expose a consuming helper for {ty} that calls {plan['callee']}")
                    finish = min(visible)
                f.emit(depth + 1, f"invoke {finish}(move {owner}, {f.fresh('status')}) either")
                continue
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
        expr = self.prepare(depth, expr)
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
