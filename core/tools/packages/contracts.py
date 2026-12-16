"""Project checked images into caller contracts and native revision facts."""
from .images import admission_bodies, bounded_worker
from .manifest import encode, public_names


def declaration_name(spelling):
    """Checked headers retain type parameters after the member name."""
    return spelling.partition("<")[0]


def defining_types(image, wanted):
    for h in image["headers"]:
        for d in h["declarations"]:
            if d["procedure"] or not d.get("sourceName"):
                continue
            words = d["header"]["words"]
            i = int(words[0] in ("private", "sealed"))
            i += int(words[i] == "mobile")
            key = declaration_name(words[i + 1]).partition("=")[0]
            if key in wanted:
                yield key, h["file"] + "::" + d["sourceName"]


def worker_label(signature):
    return f"{signature['origin']}::{signature['sourceName'] or signature['name']}"


def declaration_label(image, key, value):
    """Locate the issuing declaration even when a relay renamed its export."""
    kind, _, name = key.partition("/")
    if kind == "type":
        for _, label in defining_types(image, {name}):
            return f"type '{label}'"
    elif kind in ("proc", "impl"):
        return f"procedure '{worker_label(value[0])}'"
    elif kind == "template":
        file = value["file"]
        for label, symbol in public_names(file.partition("/")[0], image.get("logical", {}), "templates"):
            if symbol == name:
                return f"template '{file}::{label}'"
    return f"{kind} '{name}'"


def caller_signature(signature, frames):
    s = dict(signature)
    key = (s["origin"], s["sourceName"]) if s["isPrivate"] else s["name"]
    # Slot types in the source declaration participate in inference even
    # when the checked storage is identical. Shared calls already have a
    # public frame that can differ from the implementation.
    if "logicalCall" not in s and (frame := frames.get(key)):
        s["slotTypes"] = [f["slot"]["formal"]["type"] if "slot" in f else f for f in frame["entry"]]
        if logical := frame.get("logical"):
            s["logicalCall"] = logical
        else:
            s["exitTypes"] = [frame["ok"]["fields"], frame["err"]["fields"]]
    for field in ("body", "labels", "locals", "location", "cold"):
        s.pop(field, None)
    s["args"] = [dict(a, location=None) for a in s["args"]]
    return s


def contract_index(image):
    index = {}
    # A mode or result-order edit can change a caller's lowering without
    # changing the provider's checked physical frame.
    frames = {}
    type_headers = {}
    field_defaults = {}
    vocabulary = []
    for module in image["headers"]:
        for d in module["declarations"]:
            words = d["header"]["words"]
            if defaults := d.get("fieldDefaults"):
                i = next(i for i, word in enumerate(words) if word in ("record", "resource", "variant"))
                field_defaults[declaration_name(words[i + 1])] = defaults
            proc = d.get("procedure")
            if proc:
                name = declaration_name(proc["name"])
                key = (module["file"], name) if words[0] == "private" else name
                frames[key] = proc["frame"]
            elif words[0] in ("record", "resource", "variant"):
                # The source types and child selections can change without
                # any change in the stored layout.
                type_headers[declaration_name(words[1])] = words[2:]
            else:
                vocabulary.append([module["file"], words, [line["words"] for line in d["body"]]])
    for m in image["members"]:
        if "isolated" not in m["abi"] or "byteBankWrites" not in m["abi"]:
            raise ValueError("package lacks worker isolation and bank permissions; rebuild it with the current compiler")
        if "resourceFlow" not in m["abi"]:
            raise ValueError("package lacks resource effects and wait information. Rebuild with the current compiler")
        if "clobbersFP" not in m["abi"]:
            raise ValueError("package lacks floating-point control effects. Rebuild it with the current compiler")
        if "ownerReads" not in m["abi"] or "withoutDestinations" not in m["abi"]:
            raise ValueError("package lacks owner read permissions. Rebuild it with the current compiler")
        s = caller_signature(image.get("clientSignatures", {}).get(m["signature"]["name"], m["signature"]), frames)
        if any("requiredReadOnly" not in sig for sig in (m["signature"], s)):
            raise ValueError("package lacks logical readonly admission metadata. Rebuild it with the current compiler")
        obligations = [[u["goal"], u["selectedBodies"] or None] for u in m["requirements"]]
        # A specialization may reach a private opaque helper whose safety
        # differs from the aggregate facts of the public generic.
        kind = "impl/" if s["isPrivate"] else "proc/"
        index[kind + s["name"]] = [s, m["withoutRefusal"], m["mayFault"], m["workerSafe"],
                                     m["abi"]["readOnly"], obligations, m["abi"]["isolated"], m["abi"]["byteBankWrites"],
                                     m["abi"]["resourceFlow"], m["abi"]["grants"], m["abi"]["ownerReads"],
                                     m["abi"]["withoutDestinations"], m["abi"]["fp"], m["abi"]["clobbersFP"],
                                     m["abi"]["parallel"], m["abi"]["retained"]]
        if checks := m["abi"].get("conditionalReads"):
            index[kind + s["name"]].append(checks)
    for r in image["records"]:
        name = r["name"]
        if name in type_headers:
            r = dict(r, typeHeader=type_headers[name])
        if name in field_defaults:
            r = dict(r, fieldDefaults=field_defaults[name])
        index["type/" + name] = r
    for name, template in image.get("templates") or ():
        index["template/" + name] = template
    for file, scope in image.get("templateBindings", ()):
        index["templateScope/" + file] = scope
    index["vocabulary"] = vocabulary + [dict(s, source=caller_signature(s["source"], frames)) for s in image["slices"]]
    index["bindings"] = image["methods"]
    for name, module in image.get("logical", {}).items():
        index["module/" + name] = module
    return index


def vocabulary_name(row):
    if isinstance(row, dict):
        return row["source"]["name"]   # exclusive slice
    words = row[1]
    if words[:2] == ["static", "table"]:
        return words[2]
    if words[0] in ("codes", "table", "type", "domain", "bytefields", "frame"):
        return declaration_name(words[1])


def public_interface(project):
    """Resolve the root's exports in either separate source units or one packed image."""
    root = project.packages[-1]
    logical = project.images.header(root).get("logical", {})
    modules = {k: m for k, m in logical.items() if m["package"] == root.identity}

    def symbols(kind):
        return {n for module in modules.values() for n in module[kind].values()}

    tables = symbols("tables")
    workers = symbols("core") | tables
    if tables:
        index = project.call_index
        workers.update(n for n in index.calls if n.rpartition(".")[0] in tables and n not in index.private)
    workers.update(n for m in modules.values() for methods in m["inherent"].values() for n in methods.values())
    types, templates = symbols("nominals"), symbols("templates")
    wanted = {"proc/" + n for n in workers} | {"type/" + n for n in types} | {"template/" + n for n in templates}
    missing = workers | types | templates | symbols("codes")
    contracts = {"module/" + k: m for k, m in modules.items()}
    public, vocabulary = {}, {}
    policies = set()
    strict = set()
    for pkg in reversed(project.packages):
        if not missing:
            break
        index = project.index(pkg)
        policies.update(name for name, _ in index["bindings"])
        found = wanted & index.keys()
        contracts.update((k, index[k]) for k in sorted(found))
        bounded = {}
        for row in index["vocabulary"]:
            if (name := vocabulary_name(row)) in missing:
                vocabulary[name] = row
                if isinstance(row, dict):
                    bounded[bounded_worker(row)] = name
        if bounded or any(k.startswith("proc/") for k in found):
            for member in project.images.header(pkg)["members"]:
                if "proc/" + (name := member["signature"]["name"]) in found:
                    public[name] = member
                elif name not in bounded:
                    continue
                if member["abi"]["fp"]:
                    strict.add(bounded.get(name, name))
        missing.difference_update(k.split("/", 1)[1] for k in found)
        missing.difference_update(vocabulary)
    contracts["vocabulary"] = [vocabulary[n] for n in sorted(vocabulary)]
    contracts["bindings"] = public_bindings(project, public) if policies.intersection(public) else []
    return {"package": root.identity, "contracts": contracts, "modules": modules,
            **({"data": dict(data)} if (data := root.data_symbols) else {}),
            "requires_default_fp": sorted(label for label, key in public_names(root.identity, modules, "core")
                                          if key in strict),
            "optimization": {n: m["effects"] for n, m in public.items()}}


def public_bindings(project, public):
    """Keep public methods and their constraints without exposing private targets."""
    providers = [project.index(p) for p in project.packages]
    declarations = {value[0]["name"]: value[0] for provider in providers for key, value in provider.items()
                    if key.startswith(("proc/", "impl/"))}
    methods = {}
    for provider in providers:
        for name, row in provider["bindings"]:
            if name in public:
                methods.setdefault(name, []).append(row)
    bindings = []
    for name, rows in methods.items():
        # A dependency can extend a method or repeat a shared archive's targets.
        def entries(kind):
            return {encode(k): (k, v) for row in rows for k, v in row[kind]}.values()

        targets = [[types, target if target in public else None]
                   for types, target in entries("targets")]
        entry = dict(hasDefault=rows[0]["hasDefault"], targets=targets)
        if families := entries("families"):
            entry["families"] = [
                dict(receiver=n, params=f["params"], associated=f["associated"])
                for n, f in families
            ]
        receivers = []
        for receiver, target in entries("receivers"):
            body = declarations[target]
            params = dict(zip(body["params"], declarations[name]["params"][1:]))
            bounds = [[kind, params[n]] for kind, n in body["bounds"]]
            receivers.append(dict(receiver=receiver, bounds=bounds))
        if receivers:
            entry["methodReceiverBindings"] = receivers
        bindings.append([name, entry])
    return bindings


def archive_revisions(image, revision):
    index = contract_index(image)
    native = {m["signature"]["name"]: [m["abi"], m["effects"]] for m in image["members"]}
    return dict(revision=revision, index=index, native=native, opened=dict.fromkeys(admission_bodies(image), revision))


def declaration_versions(index, old, revision):
    """Track what expansion, native layout and source diagnostics can each observe."""
    def declarations(api):
        return {k for k in api if not k.startswith(("proc/", "impl/"))}

    def labels(record):
        if record and not record["isResource"] and (not record["isPrivate"] or record["openCases"]):
            if record["cases"]:
                return [name for name, _ in record["cases"]]
            return [f["name"] for f in record["fields"]]

    def layout(record):
        return dict(record, typeHeader=None, fieldDefaults=None, fields=[dict(f, location=None) for f in record["fields"]])

    prior = old.get("index", {})
    static = old.get("static_version", 0)
    located = old.get("structure_version", 0)
    native = old.get("layout_version", located)
    for key in declarations(index) | declarations(prior):
        before, after = prior.get(key), index.get(key)
        if before == after:
            continue
        if key.startswith(("template/", "templateScope/")):
            # Expanded procedures and types carry their own revisions.
            static = revision
            continue
        located = revision
        if key.startswith("type/"):
            if labels(before) != labels(after):
                static = revision
            if before and after and layout(before) == layout(after):
                continue
        native = revision
    return dict(static_version=static, structure_version=located, layout_version=native)


def source_revisions(image, old, checked):
    revision = old.get("revision", 0) + 1
    index = contract_index(image)
    changed = set(checked)
    # A changed callee can alter a caller's inferred requirements or
    # effects even when its own occupancy proof was reused.
    summaries = {m["signature"]["name"]: [m["abi"], m["effects"], m["requirements"]]
                 for m in image["members"]}
    prior = old.get("summaries", {})
    versions = {n: revision if n in changed or prior.get(n) != v else old["versions"][n]
                for n, v in summaries.items()}
    opened = old.get("opened", {})
    return dict(revision=revision, index=index, summaries=summaries, versions=versions,
                opened={n: revision if n in changed else opened.get(n, revision) for n in admission_bodies(image)},
                **declaration_versions(index, old, revision))
