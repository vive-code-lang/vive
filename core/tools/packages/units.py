"""Render checked worker recipes and compile each changed translation unit."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import time

from . import c_abi, planning
from .cache import files_current
from .compiler import write
from .manifest import encode
from .toolchain import GENERATED_INPUT


@dataclass
class Unit:
    """A translation unit and the cache receipt for its last rendering."""
    spec: dict
    path: Path
    key: str
    adapters: list[c_abi.Entry]
    receipt: dict

    @property
    def symbol(self):
        return self.spec["symbol"]

    @property
    def header(self):
        return self.symbol, self.key, self.receipt.get("type_extents", ()), self.receipt.get("inline_offsets", ())

    @property
    def object_key(self):
        return [self.key, self.receipt["generation"]]


@dataclass
class Job:
    unit: Unit
    request: dict
    declarations: str
    quote_dir: str | None
    dirty: bool


class ObjectPlan:
    """Resolve policies over the entire link before rendering any changed units."""

    def __init__(self, link, objects, linked, placement, *, pack):
        if placement.together:
            objects = planning.worker_groups(objects, placement.together)
        units = link["units"]
        self.objects = objects
        self.placement = placement
        self.workers = units
        cleanup = {n: w.spec for n, w in linked.items()} | units if linked else units
        self.protected = planning.fp_companions(units, linked, pack)
        self.masked = planning.cleanup_masks(cleanup)
        self.layouts = planning.worker_frames(units)
        self.rows, self.public_rows = planning.computed_rows(objects, units)

    def bindings(self, headers, members):
        if not headers:
            return {}
        return {origin: headers[origin] for n in members
                for origin in self.workers[n]["foreign"] + self.workers[n]["inlineForeign"] if origin in headers}

    def policy(self, symbol, members, owners, exports, bindings):
        named = []
        if owners:
            named = sorted({origin for n in members for origin in self.workers[n]["productSources"]
                            if origin.partition("/")[0] in owners})
        products = sorted({t for n in members for t in self.workers[n]["products"]})

        def select(aliases):
            return [(t, aliases[t]) for t in products if t in aliases]

        providers = {path: select(names) for origin, path in bindings.items()
                     if (names := exports.provider_aliases.get(origin.partition("/")[0]))}
        return dict(
            protect=[n for n in members if n in self.protected],
            masked=[n for n in members if n in self.masked],
            inlineWorkers=self.placement.local_definitions(members, self.workers),
            frames=sorted({item for n in members if n in self.layouts for item in self.layouts[n].items()}),
            rows=sorted(self.rows.get(symbol, {}).items()),
            sourceMembers=named,
            productAliases=select(exports.product_aliases),
            providerAliases=sorted(providers.items()),
        )


def unit_key(recipe, config, bindings, policy, declarations, adapters):
    inputs = [recipe["symbol"], config, GENERATED_INPUT, bindings, *policy["protect"]]
    if policy["masked"]:
        inputs.append({"masked": policy["masked"]})
    if declarations:
        inputs.append(declarations)
    if adapters:
        inputs.append({"c_abi": adapters})
    if recipe.get("together"):
        inputs.append({"together": recipe["members"]})
    if policy["sourceMembers"]:
        inputs.append({"sourceMembers": policy["sourceMembers"]})
    if policy["inlineWorkers"]:
        inputs.append(policy["inlineWorkers"])
    for key in ("frames", "rows", "productAliases", "providerAliases"):
        if policy[key]:
            inputs.append({key: policy[key]})
    return encode(inputs)


def prepare(session, tools, exports, plan, source_members, recipes, recent):
    """Restore each object's receipt or queue a job with the same link policy."""
    owners = set(source_members)
    units, jobs = [], []
    for i, recipe in enumerate(plan.objects):
        name = recipe["symbol"]
        members = recipe.get("members", [name])
        bindings = plan.bindings(tools.headers, members)
        policy = plan.policy(name, members, owners, exports, bindings)
        declarations = exports.declarations if bindings else ""
        adapters = [a for n in members for a in exports.adapters.get(n, ())]
        key = unit_key(recipe, tools.config, bindings, policy, declarations, adapters)
        prior = session.store.json("recipe", key, {})
        unit = Unit(recipe, session.work / f"unit{i}.o", key, adapters, prior)
        units.append(unit)
        session.stats["imported_bodies"][name] = recipe["imports"]
        quote_dir = tools.quote_dir if bindings and tools.cc else None
        dirty = quote_dir is not None and (quote_dir != prior.get("quote_dir") or not files_current(prior["headers"]))
        missing_signatures = exports.signatures and recipe["host"] and "signatures" not in prior
        if (not dirty and not missing_signatures and prior.get("compiler") == session.identity
                and recipes.rendered(recipe, prior["input"])):
            continue

        path = unit.path.with_suffix(".input")
        recipes.write(path, members, grouped="members" in recipe)
        request = dict(input=str(path), output=str(unit.path.with_suffix(".c")))
        if any(policy.values()):
            request["policy"] = policy
        if recipe.get("together"):
            request["together"] = [recent[n] for n in members] if all(n in recent for n in members) else []
        if "members" not in recipe and name in recent:
            request["position"] = recent[name]
        jobs.append(Job(unit, request, declarations, quote_dir, dirty))
    return units, jobs


def render(session, tools, exports, jobs, plan_key, previous):
    """Render a batch in Core, then compile its changed C files in parallel."""
    if not jobs:
        return
    started = time.perf_counter()
    request = dict(jobs=[job.request for job in jobs], headers=list(tools.headers.items()),
                   signatures=bool(exports.signatures or exports.adapters))
    if previous:
        request["previous"] = str(previous)
    metadata = session.work / "emitted"
    session.compiler("emit-many", write(session.work / "emit-request", request), metadata)
    session.stats["render_seconds"] = time.perf_counter() - started
    store = session.store

    def compile_unit(item):
        job, details = item
        unit = job.unit
        key, prior = unit.key, unit.receipt
        c = unit.path.with_suffix(".c")
        code = job.declarations + c.read_text()
        if unit.adapters:
            code = c_abi.wrap(code, unit.adapters, dict(details["signatures"]))
        changed = job.dirty or code != store.get("c", key)
        dependencies = prior.get("headers")
        if changed:
            if tools.cc:
                if job.declarations or unit.adapters:
                    c.write_text(code)
                dependencies = tools.compile(unit.path, job.quote_dir)
                store.save("object", key, unit.path.read_bytes())
            store.save("c", key, code)

        receipt = dict(input=[plan_key, unit.spec["revision"]], compiler=session.identity,
                       generation=prior.get("generation", 0) + int(changed))
        if unit.spec["host"]:
            store.save("entry-header", key, Path(str(c) + ".h").read_bytes())
            if exports.signatures:
                receipt["signatures"] = dict(details["signatures"])
                for name in ("results", "objects"):
                    if details[name]:
                        receipt[name] = dict(details[name])
        if functions := details.get("foreignFunctions"):
            receipt["foreignFunctions"] = functions
        if details["typeExtents"]:
            receipt["type_extents"] = details["typeExtents"]
        if details["inlineOffsets"]:
            receipt["inline_offsets"] = details["inlineOffsets"]
        if job.quote_dir:
            receipt.update(headers=dependencies, quote_dir=job.quote_dir)
        store.save("recipe", key, encode(receipt))
        store.save("remarks", key, Path(str(c) + ".remarks").read_text())
        unit.receipt = receipt
        return unit.symbol, changed

    emitted = zip(jobs, json.loads(metadata.read_bytes()), strict=True)
    with ThreadPoolExecutor() as pool:
        for name, changed in pool.map(compile_unit, emitted):
            session.stats["optimized"].append(name)
            if changed and tools.cc:
                session.stats["objects"].append(name)
