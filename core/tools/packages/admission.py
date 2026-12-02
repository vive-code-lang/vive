"""Admit independent packages and index the interfaces their consumers actually used."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from threading import Lock
import time

import distribution
from cache import file_stamps, stamp
from compiler import write
from images import Images, method_targets
from manifest import closure, encode


def contracts(image):
    index = {}
    bound = {target for _, row in image["methods"] for target in method_targets(row)}
    # A mode or result-order edit can change a caller's lowering without
    # changing the provider's checked physical frame.
    logical_calls = {}
    vocabulary = []
    for module in image["headers"]:
        for d in module["declarations"]:
            words = d["header"]["words"]
            proc = d.get("procedure")
            if proc:
                if words[0] != "private" and (logical := proc["frame"].get("logical")):
                    logical_calls[proc["name"].partition("<")[0]] = logical
            elif words[0] not in ("import", "record", "resource", "variant"):
                vocabulary.append([module["file"], words, [line["words"] for line in d["body"]]])
    for m in image["members"]:
        if "requiredReadOnly" not in m["signature"]:
            raise ValueError("package lacks logical readonly admission metadata; rebuild it with the current compiler")
        s = dict(image.get("clientSignatures", {}).get(m["signature"]["name"], m["signature"]))
        if "requiredReadOnly" not in s:
            raise ValueError("client signature lacks logical readonly admission metadata; rebuild it with the current compiler")
        if s["isPrivate"] and s["name"] not in bound:
            continue
        if s["name"] in logical_calls:
            s["logicalCall"] = logical_calls[s["name"]]
        for field in ("body", "labels", "locals", "location", "cold"):
            s.pop(field, None)
        s["args"] = [dict(a, location=None) for a in s["args"]]
        obligations = [[u["goal"], u.get("selectedBody")] for u in m["requirements"]]
        kind = "impl/" if s["isPrivate"] else "proc/"
        index[kind + s["name"]] = [s, m["withoutRefusal"], m["mayFault"], m["workerSafe"],
                                     m["abi"]["readOnly"], obligations, m["abi"]["isolated"]]
    for r in image["records"]:
        index["type/" + r["name"]] = r
    index["vocabulary"] = vocabulary + image["slices"]
    index["bindings"] = image["methods"]
    for name, module in image.get("logical", {}).items():
        index["module/" + name] = module
    return index


def dependencies_of(product, available):
    # Resolved calls and the complete nominal closure used during admission.
    used = {"vocabulary", "bindings"}
    for _, previous in product["cache"]:
        key = previous["key"]
        used.update("proc/" + decl["name"] for decl, _ in key["calls"])
        used.update("type/" + r["name"] for r in key["records"])
    # Dispatch can cross a generic helper or a package. The selected body can
    # strengthen its requirements while its method and binding stay identical.
    for _, methods in available.get("bindings", ()):
        for _, row in methods:
            for target in method_targets(row):
                used.update(("impl/" + target, "proc/" + target))
    observed = {name: value for name, value in available.items() if name in used}
    for name in product["missingCalls"]:
        key = "proc/" + name
        observed[key] = available.get(key)
    return observed


def public_contracts(index, providers):
    """Project the package API without exposing private dispatch symbols."""
    declarations = {key: value[0] for provider in providers for key, value in provider.items()
                    if key.startswith(("proc/", "impl/"))}
    visible = {key: value for key, value in index.items() if not key.startswith("impl/")}
    bindings = []
    for name, row in index["bindings"]:
        method = declarations.get("proc/" + name)
        if method is None:
            continue
        targets = [[types, target if "proc/" + target in declarations else None]
                   for types, target in row["targets"]]
        entry = dict(hasDefault=row["hasDefault"], targets=targets)
        if row["families"]:
            entry["families"] = [
                dict(receiver=n, params=f["params"], associated=f["associated"])
                for n, f in row["families"]
            ]
        receivers = []
        for receiver, target in row.get("receivers", ()):
            body = declarations.get("impl/" + target) or declarations["proc/" + target]
            params = list(zip(method["params"][1:], body["params"]))
            bounds = {k: [param for param, impl in params if impl in body[k]]
                      for k in ("keyParams", "orderParams")}
            receivers.append(dict(receiver=receiver, **bounds))
        if receivers:
            entry["methodReceiverBindings"] = receivers
        bindings.append([name, entry])
    return dict(visible, bindings=bindings)


def native_facts(image):
    return {m["signature"]["name"]: [m["abi"],m["effects"]] for m in image["members"]}


class Visibility:
    """Global provider occurrences and direct interface changes for this build."""

    def __init__(self):
        self.first = {}
        self.ambiguous = set()
        self.bindings = set()
        self.native = set()
        self.names = set()
        self.simple = True
        self.lock = Lock()

    def publish(self, index, facts, simple):
        with self.lock:
            # A full environment resolves private names, dispatch and equal
            # declarations reached through distinct providers.
            self.simple = self.simple and simple and self.names.isdisjoint(facts)
            self.names.update(facts)
            for name, value in index.items():
                if name in ('bindings', 'vocabulary'):
                    if value:
                        self.bindings.add(name)
                elif name in self.first:
                    if self.first[name] != value:
                        self.ambiguous.add(name)
                else:
                    self.first[name] = value
            self.native.update(facts)

    def independent(self, product=None):
        with self.lock:
            if not self.simple or product is None:
                return self.simple
            names = (m["signature"]["name"] for m in product["image"]["members"])
            return self.names.isdisjoint(names) and self.names.isdisjoint(product["missingCalls"])

    def needs_environment(self, package, old, used, observed, changed):
        if not package.dependencies:
            return False
        # Unchanged indirect interfaces were already validated together on the
        # preceding build. New topology or a changed interface must be checked.
        if old and not changed:
            return False
        return (bool(self.ambiguous) or bool(self.bindings) or
                any(name in self.first for name in used) or
                any(name in self.native for name in observed))

    def collides(self, index):
        return any(name not in ('bindings', 'vocabulary') and name in self.first for name in index)


def only_procedures(image, index):
    return (not image["records"] and not image["residents"] and not image["slices"] and
            not index["vocabulary"] and not index["bindings"] and
            all(not m["signature"]["params"] and not m["signature"]["isMethod"]
                for m in image["members"]))


def admit(packages, compiler, compiler_id, store, work, stats, *, source_locations=False):
    images = Images(store, work)
    index_stamp = stamp(__file__)
    indices, installed, body_versions, structure, exported_facts = {}, {}, {}, {}, {}
    environment_versions = {}
    visibility = Visibility()
    def admit_one(pair):
        idx, p = pair
        checked, reused, admitted, refreshed = [], [], [], []
        if p.binary:
            old = store.json("admission", p.key, {})
            info = distribution.metadata(p.path)
            for name, row in info["objects"].items():
                previous = installed.get(name)
                if previous is not None and previous[0] != p.path:
                    other_path, other_target, other_row = previous
                    if other_target != info["target"] or distribution.object_bytes(other_path,other_row) != distribution.object_bytes(p.path,row):
                        raise ValueError(f"conflicting prebuilt workers for {name}")
                installed[name] = (p.path, info["target"], row)
            files = file_stamps([p.path])
            if old.get("files") != files or old.get("index_stamp") != index_stamp:
                _, image = distribution.read(p.path)
                index = contracts(image)
                old = dict(files=files, index_stamp=index_stamp, index=index, native=native_facts(image), simple=only_procedures(image, index), revision=old.get("revision", 0)+1)
                store.save("admission", p.key, encode(old))
                images.put(p, image)
            indices[p.key] = old["index"]
            for name in old["index"]:
                if name.startswith("proc/"):
                    body_versions[name[5:]] = [p.key, old["revision"]]
            structure[p.key] = old["revision"]
            exported_facts[p.key] = old["native"]
            environment_versions[p.key] = old["revision"]
            visibility.publish(old["index"], old["native"], old.get("simple", False))
            return checked, reused, admitted, refreshed
        old = store.json("admission", p.key, {})
        inputs = [compiler_id, index_stamp, p.sources, p.providers, [d.key for d in p.dependencies]]
        if p.modules:
            inputs.append(p.modules)
        dependency_versions = [environment_versions[d.key] for d in p.dependencies]
        graph_changed = inputs != old.get("inputs") or dependency_versions != old.get("dependency_versions")
        try:
            same_files = bool(old) and file_stamps(old["files"]) == old["files"]
        except FileNotFoundError:
            same_files = False
        used, observed = old.get("uses", {}), old.get("native_uses", {})
        deps = None
        available, facts = {}, {}

        def load_environment():
            nonlocal deps
            if deps is not None:
                return
            deps = closure(p)
            for d in deps:
                facts.update(exported_facts[d.key])
                for name, value in indices[d.key].items():
                    if name in ("vocabulary", "bindings"):
                        if value:
                            available.setdefault(name, []).append([d.identity, value])
                    elif name in available and available[name] != value:
                        raise ValueError(f"duplicate visible declaration {name} in dependencies of {p.identity}")
                    else:
                        available[name] = value
        if (p.modules and graph_changed) or visibility.needs_environment(p, old, used, observed, graph_changed):
            load_environment()
        env_same = not graph_changed or (all(available.get(k) == v for k, v in used.items()) and
            all(available.get(k) == used.get(k) for k in ("vocabulary", "bindings")))
        same_admission = same_files and inputs == old.get("inputs") and env_same
        same_native = not graph_changed or observed == {n: facts.get(n) for n in observed}
        if same_admission and same_native:
            index = old["index"]
            versions = old["versions"]
            summaries = old["summaries"]
            structure_version = old["structure_version"]
            revision = old["revision"]
        else:
            independent = not p.modules and not same_admission and deps is None and visibility.independent()
            if not independent:
                load_environment()
            if same_admission:
                paths = [images.admission_path(p, full=True), *[images.admission_path(d) for d in deps]]
                dest = work / f"{idx}.refreshed"
                compiler("refresh", write(work / f"{idx}.refresh-request", paths), dest)
                image = json.loads(dest.read_bytes())
                if logical := images.header(p).get("logical"):
                    image["logical"] = logical
                    image["clientSignatures"] = images.header(p).get("clientSignatures", {})
                    image["entryRanges"] = images.header(p).get("entryRanges", {})
                files, uses = old["files"], old["uses"]
                observed = {n: facts.get(n) for n in observed}
                refreshed = [p.identity]
            else:
                previous = store.get("memo", p.key)
                prev = work / f"{idx}.previous"
                if old.get("inputs", [None])[0] != compiler_id:
                    previous = None
                if previous:
                    prev.write_text(previous)
                req = dict(identity=p.identity, directory=str(p.path.parent), sources=p.sources,
                           logicalModules=p.modules, logicalImports=[v for k,v in available.items() if k.startswith("module/")],
                           providers=sorted(p.providers.items()), imports=[images.admission_path(d) for d in (deps or ())],
                           previous=str(prev) if previous else None)
                dest = work / f"{idx}.admitted"
                while True:
                    start = time.time_ns()
                    request = write(work / f"{idx}.request", req)
                    try:
                        if independent:
                            try:
                                compiler("admit", request, dest)
                                standalone = json.loads(dest.read_bytes())
                            except ValueError:
                                standalone = None
                            if standalone is None or not visibility.independent(standalone):
                                independent = False
                                load_environment()
                                req["imports"] = [images.admission_path(d) for d in deps]
                                request = write(work / f"{idx}.request", req)
                                compiler("admit", request, dest)
                        else:
                            compiler("admit", request, dest)
                    except ValueError:
                        # Compile-time execution of an imported initializer can
                        # require its body. Give the checker the available definitions.
                        if not deps:
                            raise
                        full = dict(req, imports=[images.admission_path(d, full=True) for d in deps])
                        compiler("admit", write(work / f"{idx}.full", full), dest)
                    result = json.loads(dest.read_bytes())
                    files = file_stamps(result["files"])
                    if all(st[4] <= start for st in files.values()):
                        break
                checked, reused, admitted = result["checked"], result["reused"], [p.identity]
                image = result["image"]
                if result["logical"]:
                    image["logical"] = result["logical"]
                    image["clientSignatures"] = result["clientSignatures"]
                    image["entryRanges"] = result["entryRanges"]
                uses = dependencies_of(result, available)
                uses.update({key:available[key] for key in result["logicalUses"]})
                observed = {c["name"]: facts[c["name"]] for _, row in result["cache"]
                            for c, _ in row["key"]["calls"] if c["name"] in facts}
                store.save("memo", p.key, encode(result["cache"]))
            revision = old.get("revision", 0) + 1
            images.put(p, image)
            index = contracts(image)
            old_versions = old.get("versions", {})
            changed_procs = set(checked)
            # A changed callee can alter a caller's inferred requirements or
            # effects even when its own occupancy proof was reused.
            summaries = {m["signature"]["name"]: [m["abi"], m["effects"], m["requirements"]]
                         for m in image["members"]}
            old_summaries = old.get("summaries", {})
            versions = {n: revision if n in changed_procs or old_summaries.get(n) != v else old_versions[n]
                        for n, v in summaries.items()}
            def declarations(api):
                return {k: v for k, v in api.items() if not k.startswith("proc/")}
            structure_version = (old.get("structure_version", 0) if
                                 declarations(index) == declarations(old.get("index", {})) else revision)
            updated = dict(inputs=inputs, files=files, index=index,
                         structure_version=structure_version, versions=versions, summaries=summaries,
                         uses=uses, native_uses=observed, revision=revision)
        if deps is None and visibility.collides(index) and (graph_changed or not same_admission):
            load_environment()
        collision = (index.keys() & available.keys()) - {"bindings", "vocabulary"}
        if collision:
            raise ValueError(f"{p.identity} redeclares imported {min(collision)}")
        indices[p.key] = index
        # A line-only edit can reuse admission and still move a native breakpoint.
        structure[p.key] = revision if source_locations else structure_version
        body_versions.update({n: [p.key, v] for n, v in versions.items()})
        exported_facts[p.key] = {n: s[:2] for n,s in summaries.items()}
        # A consumer can reach ancestors directly, even if this package itself
        # never mentions the changed name or native effect.
        changed = (graph_changed or index != old.get("index") or
                   exported_facts[p.key] != {n: s[:2] for n,s in old.get("summaries", {}).items()})
        environment_versions[p.key] = old.get("environment_version", 0) + int(changed)
        simple = old.get("simple", False) if same_admission and same_native else only_procedures(image, index)
        if changed or not (same_admission and same_native):
            if same_admission and same_native:
                updated = dict(old)
            updated["simple"] = simple
            updated.update(dependency_versions=dependency_versions, environment_version=environment_versions[p.key])
            store.save("admission", p.key, encode(updated))
        visibility.publish(index, exported_facts[p.key], simple)
        return checked, reused, admitted, refreshed

    # Package dependencies determine admission order. Slots within a level
    # are independent. Consume results in declaration order for diagnostics.
    levels, depth = {}, {}
    for pair in enumerate(packages):
        pkg = pair[1]
        depth[pkg.key] = max((depth[d.key] + 1 for d in pkg.dependencies), default=0)
        levels.setdefault(depth[pkg.key], []).append(pair)
    with ThreadPoolExecutor() as pool:
        for batch in levels.values():
            results = map(admit_one, batch) if len(batch) == 1 else pool.map(admit_one, batch)
            for checked, reused, admitted, refreshed in results:
                stats["checked"].extend(checked)
                stats["reused"].extend(reused)
                stats["admitted_packages"].extend(admitted)
                stats["refreshed_packages"].extend(refreshed)
    return images, indices, installed, body_versions, structure
