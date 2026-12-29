"""Resolve checked worker parameters, direct call slots and required authority."""
from collections import defaultdict
import json

from .contracts import procedure_key, signature_key, worker_label
from .images import selected_workers, supplier_order
from .review import direct_calls


def formals(decl, frame, client):
    """Map physical positions only when the header has a one-to-one layout."""
    if client:
        shape = client["logicalCall"]
        roles = shape["formals"]
        logical = shape if "consumed" in shape else None
    elif frame:
        logical = frame.get("logical")
        roles = [(s["name"], s["mode"]) for f in frame["entry"] if (s := f.get("slot", {}).get("formal"))]
    else:
        logical, roles = None, []
    shape = logical or {}
    defaults = dict(shape.get("defaults") or ())
    paths = dict(shape.get("inputPaths") or ())
    aligned = len(roles) == len(decl["args"]) and not (frame and any("group" in f for f in frame["entry"]))
    for i, arg in enumerate(decl["args"]):
        name, mode = roles[i] if aligned else (arg["name"], "unknown")
        if not arg["live"]:
            mode = "output"
        elif mode == "place":
            if name in shape.get("consumed", ()):
                mode = "take"
            else:
                mode = "read" if logical is not None else "frame"
        elif mode == "value":
            mode = "val"
        row = dict(formal=".".join(paths[name]) if name in paths else name, mode=mode, type=arg["ty"])
        if name != arg["name"]:
            row["physical"] = arg["name"]
        for key in ("loanFrom", "otherOrigins", "secondView"):
            if arg.get(key):
                row[key] = arg[key]
        if name in defaults:
            row["default"] = str(defaults[name])
        yield row


def literal_inputs(code, sites):
    """Only attribute literals along straight-line, unambiguous assignments.

    A constant equal to a default is NOT evidence that the operand was omitted.
    A call, join or unrecognized write ends the evidence, even for a temporary.
    """
    incoming = defaultdict(int, {0: 1})
    for ins in code:
        if isinstance(ins, dict) and "step" in ins:
            step = ins["step"]
            incoming[step["yes"]] += 1
            if step["no"] != step["yes"]:
                incoming[step["no"]] += 1
        elif isinstance(ins, dict) and "jump" in ins:
            incoming[ins["jump"]["target"]] += 1
    values = {}
    for pc, ins in enumerate(code):
        if incoming[pc] != 1:
            values.clear()
        if pc in sites:
            for arg in sites[pc]:
                if arg["mode"] != "output" and arg["slot"] in values:
                    arg["literal"] = values[arg["slot"]]
                    if "default" in arg:
                        arg["default_used"] = "unknown" if arg["default"] == arg["literal"] else False
        step = ins.get("step") if isinstance(ins, dict) else None
        if not step or step["yes"] != pc + 1:
            values.clear()
            continue
        match step["op"]:
            case {"set": {"dst": dst, "a": {"lit": {"value": n}}}}:
                values[dst] = str(n)
            case {"scalar": {"dst": dst, "instr": {"integer": {"op": {"fn": "set", "src": rep},
                                                              "a": {"lit": {"value": n}}}}}}:
                value = int(n)
                # Core.intWord encodes even narrow negative literals modulo 2^64.
                if rep["signed"] and value >= 1 << 63:
                    value -= 1 << 64
                values[dst] = str(value)
            case _:
                values.clear()


class Workers:
    def __init__(self, project):
        self.images = project.images
        self.index = project.call_index
        self.members, self.keys, self.frames, self.clients = {}, {}, {}, {}
        for pkg in supplier_order(reversed(project.packages)):
            header = self.images.header(pkg)
            for member, key in self.images.members(pkg):
                name = member["signature"]["name"]
                self.members.setdefault(name, member)
                if key:
                    self.keys.setdefault(name, key)
            for file in header["headers"]:
                for d in file["declarations"]:
                    if d["procedure"]:
                        self.frames.setdefault(procedure_key(file, d), d["procedure"]["frame"])
            for name, client in header.get("clientSignatures", {}).items():
                self.clients.setdefault(name, client)

    def body(self, name):
        if key := self.keys.get(name):
            return json.loads(self.images.encoded_body(key))

    def label(self, name):
        return worker_label(self.members[name]["signature"]) if name in self.members else name

    def arguments(self, name):
        decl = self.members[name]["signature"]
        return list(formals(decl, self.frames.get(signature_key(decl)), self.clients.get(name)))

    def calls(self, body, target=None):
        if body is None:
            return None
        args = body["decl"]["args"]
        slots = args + body["decl"]["locals"]
        aliases = dict(body["decl"]["sourceSlots"])
        rows = []
        for pc, step, call in direct_calls(body):
            name = call["name"]
            if target is not None and name != target:
                continue
            roles = self.arguments(name) if name in self.members else []
            bindings = []
            for i, n in enumerate(call["args"]):
                place = slots[n]["name"]
                role = roles[i] if i < len(roles) else dict(formal=None, mode="unknown")
                arg = dict(role, slot=n, place=aliases.get(place, place), actual_type=slots[n]["ty"],
                           origin="argument" if n < len(args) else "local")
                if "default" in arg:
                    arg["default_used"] = "unknown"
                bindings.append(arg)
            rows.append(dict(pc=pc, callee=self.label(name), worker=name, arguments=bindings,
                             types=call["types"], windows=call["windows"], success=step["yes"], refusal=step["no"]))
        if rows:
            literal_inputs(body["code"], {row["pc"]: row["arguments"] for row in rows})
        return rows

    def effects(self, entry, body, detail):
        # Core.Spawn.required: declared bounds, checked dispatch gates and
        # retained interface obligations propagate through calls and methods.
        parents = defaultdict(list)
        required, unknown = set(), set()
        pending = [entry]
        seen = {entry}
        for name in pending:
            if name not in self.members:
                unknown.add(name)
                continue
            decl = self.members[name]["signature"]
            bound = decl.get("spawn")
            if bound:
                required.add(name)
            elif bound is None:
                checked = body if name == entry else self.body(name)
                if checked is None:
                    unknown.add(name)
                elif (any(line.get("requiresSpawn") for line in checked["decl"]["body"]) or
                      any(isinstance(i, dict) and i.get("step", {}).get("op") == "joinStart" for i in checked["code"])):
                    required.add(name)
            if bound is not None and not detail:
                continue
            for child in (*self.members[name]["calls"], *self.index.methods.get(name, ())):
                if bound is None:
                    parents[child].append(name)
                if child not in seen:
                    seen.add(child)
                    pending.append(child)
        required = selected_workers(parents, required)
        unknown = selected_workers(parents, unknown)

        def row(name):
            bound = self.members[name]["signature"].get("spawn")
            effective = ["spawn"] if name in required else None if name in unknown else []
            return dict(declared=["spawn"] if bound else [], policy="infer" if bound is None else "bound",
                        effective=effective)

        result = row(entry)
        if detail:
            member = self.members[entry]
            result.update(summary=member["effects"], resource_flow=member["abi"]["resourceFlow"],
                          trust=member["abi"]["grants"],
                          dependencies=[dict(worker=n, procedure=self.label(n), **row(n)) for n in pending[1:]
                                        if n in self.members and (n in required or n in unknown)])
        return result
