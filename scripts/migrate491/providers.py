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
        if loan := plan.get("resident"):
            output = plan["formals"][loan["output"]]
            if output["ty"]["kind"] == "nominal":
                yield plan, "resourceType", output["type"]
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


def return_arm(fn, depth, tag, fields, slots, singleton=None):
    """Exit slots follow constructor order. A singleton needs no word slot."""
    types = list(map(fn.ty, fields))
    if len(slots) + (singleton is not None) != len(types):
        raise Review(f"project the {tag} payload of {fn.name}")
    slots = iter(slots)
    values, live, checks = [], [], []
    for ty in types:
        if singleton is not None and ty not in fn.module.resources:
            values.append(str(singleton))
            continue
        value, original = next(slots)
        if ty in fn.module.resources:
            if ty in fn.module.backing:
                owner = fn.fresh("owner")
                fn.emit(depth, f"{owner} := {ty}(move {value})")
                value = owner
            live.append((value, ty, None))
            value = "move " + value
        elif ty != original:
            value = fn.module.slot_value(value, original, ty)
            checks.append(len(values))
        values.append(value)
    # A returned owner still needs settlement if checking its sibling refuses.
    if live and checks:
        fn.duties.recovery(depth, live)
        for index in checks:
            name = fn.fresh("field")
            fn.emit(depth, f"{name} := {values[index]}")
            values[index] = name
        fn.emit(depth, "on fail fail")
    fn.emit(depth, "return " + stored(fn, tag, ", ".join(values)))


def wrapper(fn, plan, slot):
    """Project each exit by its checked slot index, including returned inputs."""
    arms = fn.module.alternatives(fn.checked["result"])
    variant = plan["stored"]
    if plan.get("resident") and slot is None:
        raise Review(f"keep the returned {plan['resident']['role']} anchored to its parent")
    if not variant and arms.keys() != {"Ok", "Err"}:
        raise Review(f"adapt the provider mapping of {fn.name}")
    words = plan.get("wordViews", ())
    args = [None] * len(plan["formals"])
    for (name, ty), i in zip(fn.checked["parameters"], plan["inputs"]):
        wrapped = fn.ty(ty) in fn.module.backing
        if i in plan.get("ownerViews", ()):
            if wrapped:
                args[i] = "&" + name + ".backing"
            else:
                args[i] = name if name in fn.views else "&" + name
        elif wrapped:
            if fn.checked["access"].get(name) == "take":
                args[i] = fn.fresh(name + "_backing")
                fn.emit(1, f"unpack {name} {args[i]}")
            else:
                args[i] = name + ".backing"
        elif i in words or plan["formals"][i]["type"] == "word":
            saved = fn.fresh(name + "_arg")
            value = fn.module.slot_value(name, fn.ty(ty), "word")
            fn.emit(1, f"{saved} := {value}")
            args[i] = "&" + saved if i in words else saved
        else:
            args[i] = name
    if slot:
        args[plan["resident"]["output"]] = slot
    for i, formal in enumerate(plan["formals"]):
        if args[i] is None:
            args[i] = fn.fresh(formal["name"])
    call = f"invoke {target(plan)}({', '.join(args)})"
    if slot:
        fn.emit(1, f"if !try {call} fail {plan['err']['singleton']}")
        fn.emit(1, "return")
        return
    if variant:
        fn.emit(1, call + " ?")
        fn.emit(1, "match " + args[variant["slot"]])
        for arm in variant["arms"]:
            tag = arm["name"]
            slots = [(fn.fresh("field"), ty) for ty in arm["types"]]
            names = ", ".join(name for name, _ in slots)
            fn.emit(2, tag + (f"({names})" if slots else "") + " =>")
            return_arm(fn, 3, tag, arms[tag], slots)
        return
    if plan["withoutRefusal"]:
        fn.emit(1, call + " ?")
        depth, outcomes = 1, ("Ok",)
    else:
        fn.emit(1, "if try " + call)
        depth, outcomes = 2, ("Ok", "Err")
    for tag in outcomes:
        if tag == "Err":
            fn.emit(1, "else")
        edge = plan[tag.lower()]
        slots = [(args[i], plan["formals"][i]["type"]) for i in edge["outputs"]]
        return_arm(fn, depth, tag, arms[tag], slots, edge["singleton"])


class Duties:
    """Carry an error through the live finalizers in reverse acquisition order."""
    def __init__(self, fn):
        self.fn = fn
        self.live = []
        # Retained inputs also need checked arithmetic. Their caller runs the finalizer.
        self.entries = {tuple(site): [(n, ty, policy) for retained, (n, (ty, policy)) in held if not retained]
                        for site, held in fn.module.owners.get(fn.name, ())}

    def track(self, depth, live):
        if live != self.live:
            self.live = live
            self.recovery(depth, live)

    selectors = {"field": "root", "index": "position"}

    def arguments(self, expr):
        args = expr["args"]
        return list(zip(args, self.fn.modes(expr) or [None] * len(args)))

    def transfers(self, arg, mode, owners):
        if arg["kind"] == "name":
            return mode == "take" and arg["name"]["text"] in owners
        if key := self.selectors.get(arg["kind"]):
            return self.transfers(arg[key], None, owners)
        return arg["kind"] == "call" and any(
            self.transfers(a, m, owners) for a, m in self.arguments(arg))

    def prepare(self, depth, expr, site=None):
        live = self.entries.get(site, self.live)
        if live and expr and (key := self.selectors.get(expr["kind"])):
            self.track(depth, live)
            return {**expr, key: self.prepare(depth, expr[key])}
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
                        if arg["kind"] == "name" and mode in ("take", "edit", "view"):
                            continue
                        if mode in ("edit", "view"):
                            raise Review("name the place before transferring this duty")
                        if arg["kind"] not in ("literal", "boolean"):
                            args[i] = self.fn.save(depth, self.prepare(depth, arg))
                            if mode == "take":
                                # A later failure now settles the computed owner.
                                name = args[i]["name"]["text"]
                                ty = self.fn.expressions[arg["site"]["line"], arg["site"]["column"]]
                                self.track(depth, [*self.live, (name, ty, None)])
                                consumed.add(name)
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
        for owner, ty, _ in reversed(live):
            self.clean(depth + 1, owner, ty)
        f.emit(depth + 1, "fail")

    def clean(self, depth, owner, raw):
        """Open the held alternative and settle owning fields in reverse order."""
        f = self.fn
        ty = f.ty(raw)
        if ty in f.module.products:
            fields = [(f.fresh(name), t) for name, t in f.module.products[ty]]
            f.emit(depth, "unpack " + owner + " " + " ".join(name for name, _ in fields))
            for name, t in reversed(fields):
                if f.module.owns(t):
                    self.clean(depth, name, t)
            return
        if arms := f.module.alternatives(raw):
            f.emit(depth, "match " + owner)
            after = None
            for tag, types in arms.items():
                fields = [(f.fresh("held") if f.module.owns(t) else "_", t) for t in types]
                pattern = tag + ("(" + ", ".join(name for name, _ in fields) + ")" if fields else "")
                owned = [(name, t) for name, t in fields if name != "_"]
                if not owned:
                    after = after or f.fresh("settled")
                    f.emit(depth + 1, pattern + " => goto " + after)
                    continue
                f.emit(depth + 1, pattern + " =>")
                for name, t in reversed(owned):
                    self.clean(depth + 2, name, t)
            if after:
                f.emit(depth, after + ":")
            return
        finish = f.module.resources[ty]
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
            f.emit(depth, f"invoke {finish}(move {owner}, {f.fresh('status')}) either")
            return
        actual = [owner if p["entry"] else f.fresh(p["name"]) for p in plan["formals"]]
        f.emit(depth, f"invoke {target(plan)}({', '.join(actual)}) either")

    def error(self, depth, value):
        f = self.fn
        if self.live:
            ty = f.ty(f.checked["result"]["Result"][1])
            carry = f.fresh("cause")
            f.emit(depth, f"{carry}:{ty} := {value}")
            for i in reversed(range(len(self.live))):
                owner, raw, policy = self.live[i]
                finish = f.module.resources.get(f.ty(raw))
                if not finish:
                    raise Review(f"settle the fields of {owner} on this error exit")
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
        mode = "move " if f.module.owns(raw["Result"][0]) else ""
        f.emit(depth + 2, f"{name} = {mode}{value}")
        f.emit(depth + 1, f"Err({code}) =>")
        self.error(depth + 2, code)
        if policy:
            finish = f.module.resources.get(ty)
            if finish not in f.module.plans:
                raise Review(f"bind the finalizer of {ty} to its provider")
            self.live = [*self.live, (name, raw["Result"][0], policy)]
            self.recovery(depth, self.live)
