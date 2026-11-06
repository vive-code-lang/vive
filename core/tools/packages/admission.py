"""Admit independent packages and index the interfaces their consumers actually used."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import time

import distribution
from cache import file_stamps
from compiler import execute, write
from images import Images
from manifest import closure, encode


def contracts(image):
    public = {}
    for m in image["members"]:
        s = dict(m["signature"])
        if s["isPrivate"]:
            continue
        for field in ("body", "labels", "locals", "location", "cold"):
            s.pop(field, None)
        s["args"] = [dict(a, location=None) for a in s["args"]]
        obligations = [[u["goal"], u.get("selectedBody")] for u in m["requirements"]]
        public["proc/" + s["name"]] = [s, m["withoutRefusal"], m["mayFault"], m["workerSafe"],
                                       m["abi"]["readOnly"], obligations]
    for r in image["records"]:
        public["type/" + r["name"]] = r
    # Layout definitions and method bindings also affect lexical resolution.
    vocabulary = []
    for module in image["headers"]:
        for d in module["declarations"]:
            words = d["header"]["words"]
            if d.get("procedure") is None and words[0] not in ("import", "record", "resource", "variant"):
                vocabulary.append([module["file"], words, [line["words"] for line in d["body"]]])
    public["vocabulary"] = vocabulary + image["slices"]
    public["bindings"] = image["methods"]
    return public


def dependencies_of(product, available):
    # Resolved calls and the complete nominal closure used during admission.
    used = {"vocabulary", "bindings"}
    for _, previous in product["cache"]:
        key = previous["key"]
        used.update("proc/" + decl["name"] for decl, _ in key["calls"])
        used.update("type/" + r["name"] for r in key["records"])
    # Transitive requirements of generic methods can depend on later bindings.
    return {name: value for name, value in available.items() if name in used}


def native_facts(image):
    return {m["signature"]["name"]: [m["abi"],m["effects"]] for m in image["members"]}


def admit(packages, compiler, compiler_id, store, work, stats):
    images = Images(store, work)
    indices, installed, body_versions, structure, exported_facts = {}, {}, {}, {}, {}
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
            if old.get("files") != files:
                _, image = distribution.read(p.path)
                index = contracts(image)
                old = dict(files=files, index=index, native=native_facts(image), revision=old.get("revision", 0)+1)
                store.save("admission", p.key, encode(old))
                images.put(p, image)
            indices[p.key] = old["index"]
            for name in old["index"]:
                if name.startswith("proc/"):
                    body_versions[name[5:]] = [p.key, old["revision"]]
            structure[p.key] = old["revision"]
            exported_facts[p.key] = old["native"]
            return checked, reused, admitted, refreshed
        deps = closure(p)
        available = {}
        facts = {}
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
        old = store.json("admission", p.key, {})
        inputs = [compiler_id, p.sources, p.providers, [d.key for d in deps]]
        try:
            same_files = bool(old) and file_stamps(old["files"]) == old["files"]
        except FileNotFoundError:
            same_files = False
        used = old.get("uses", {})
        env_same = all(available.get(k) == v for k, v in used.items())
        # An empty vocabulary/binding set can gain its first member.
        env_same = env_same and all(available.get(k) == used.get(k) for k in ("vocabulary", "bindings"))
        same_admission = same_files and inputs == old["inputs"] and env_same
        observed = old.get("native_uses", {})
        same_native = observed == {n: facts.get(n) for n in observed}
        if same_admission and same_native:
            index = old["index"]
            versions = old["versions"]
            summaries = old["summaries"]
            structure_version = old["structure_version"]
            revision = old["revision"]
        else:
            if same_admission:
                paths = [images.admission_path(p, full=True), *[images.admission_path(d) for d in deps]]
                dest = work / f"{idx}.refreshed"
                execute([compiler,"refresh",write(work / f"{idx}.refresh-request",paths),dest])
                image = json.loads(dest.read_bytes())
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
                           providers=sorted(p.providers.items()), imports=[images.admission_path(d) for d in deps],
                           previous=str(prev) if previous else None)
                dest = work / f"{idx}.admitted"
                request = write(work / f"{idx}.request", req)
                while True:
                    start = time.time_ns()
                    try:
                        execute([compiler, "admit", request, dest])
                    except ValueError:
                        # Compile-time execution of an imported initializer can
                        # require its body. Give the checker the available definitions.
                        if not deps:
                            raise
                        full = dict(req, imports=[images.admission_path(d, full=True) for d in deps])
                        execute([compiler, "admit", write(work / f"{idx}.full", full), dest])
                    result = json.loads(dest.read_bytes())
                    files = file_stamps(result["files"])
                    if all(st[4] <= start for st in files.values()):
                        break
                checked, reused, admitted = result["checked"], result["reused"], [p.identity]
                image = result["image"]
                uses = dependencies_of(result, available)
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
            store.save("admission", p.key, encode(dict(inputs=inputs, files=files, index=index,
                         structure_version=structure_version, versions=versions, summaries=summaries,
                         uses=uses, native_uses=observed, revision=revision)))
        collision = (index.keys() & available.keys()) - {"bindings", "vocabulary"}
        if collision:
            raise ValueError(f"{p.identity} redeclares imported {min(collision)}")
        indices[p.key] = index
        structure[p.key] = structure_version
        body_versions.update({n: [p.key, v] for n, v in versions.items()})
        exported_facts[p.key] = {n: s[:2] for n,s in summaries.items()}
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
            for checked, reused, admitted, refreshed in pool.map(admit_one, batch):
                stats["checked"].extend(checked)
                stats["reused"].extend(reused)
                stats["admitted_packages"].extend(admitted)
                stats["refreshed_packages"].extend(refreshed)
    return images, indices, installed, body_versions, structure
