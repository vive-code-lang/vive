"""Project checked images into caller contracts and native revision facts."""
from .images import admission_bodies, bounded_worker, method_targets, selected_workers
from .manifest import encode, public_names


def declaration_name(spelling):
    """Checked headers retain type parameters after the member name."""
    return spelling.partition("<")[0]


def signatures(image):
    yield from (m["signature"] for m in image["members"])
    yield from (s["source"] for s in image["slices"])


def issuing_file(sig):
    """Instantiated declarations can originate in a supplier's template."""
    return sig.get("issuedIn") or sig["origin"]


def local_signatures(image, label, file=None):
    """Match authored declarations, not adapters sharing their source location."""
    declarations = set()
    for header in image["headers"]:
        if file is not None and header["file"] != file:
            continue
        for decl in header["declarations"]:
            if not (proc := decl["procedure"]):
                continue
            symbol = declaration_name(proc["name"])
            source = decl.get("sourceName") or symbol
            if (source.rpartition(".")[2] if file is not None else source) == label:
                declarations.add((header["file"], symbol))
    # Published slices have an authored signature. A package-private
    # slice without an interface retains the child names on the bounded
    # worker's start slots (Core.ExclusiveSlices.namedChildren).
    adapters = {name for s in image["slices"] for _, name in s["entries"]}
    for sig in signatures(image):
        issuer = issuing_file(sig)
        if file is not None and issuer != file:
            continue
        source = sig["sourceName"]
        if (source.rpartition(".")[2] if file is not None else source) != label:
            continue
        # ProcedureScope.assignName qualifies private package symbols by origin.
        symbol = sig["name"].removesuffix("@" + sig["origin"]) if sig["isPrivate"] else sig["name"]
        # Ambient operations have a checked native signature but no
        # procedure header in the retained package vocabulary.
        if (issuer, symbol) in declarations or "ambient" in (sig["nativeLeaf"] or {}):
            yield sig
        elif (sig["name"] not in adapters and sig["childWindows"] and
              any(slot == sig["args"][1]["name"] for slot, _ in sig["sourceSlots"])):
            yield sig


def procedure_key(file, decl):
    name = declaration_name(decl["procedure"]["name"])
    if decl["header"]["words"][0] == "private":
        return file["file"], decl.get("sourceName") or name
    return name


def signature_key(sig):
    return (sig["origin"], sig["sourceName"]) if sig["isPrivate"] else sig["name"]


def selection_inputs(image):
    """Index grants and binding choices that require the supplier's checked calls."""
    storage = bool(image["records"] or image.get("selectorTypes")) or any(
        not d["procedure"] for h in image["headers"] for d in h["declarations"])
    workers, calls = [], {}
    for m in image["members"]:
        frame = m["signature"]
        name = frame["name"]
        # A recursive selected call can keep the same compact obligation
        # while a new backedge requires a different method application.
        deferred = any(u["selectedBodies"] and "binding" in u["goal"] for u in m["requirements"])
        if m["abi"]["grants"] or "storageTypes" in m or deferred:
            workers.append(name)
        # Keep the declared callback frame even after redirecting its calls.
        children = m["calls"]
        if (cb := frame["callback"]) and cb[0] not in children:
            children = [*children, cb[0]]
        if children:
            calls[name] = children
    # Body calls select physical adapters. Their authored frame belongs
    # to the slice source. Keep the group together in either direction.
    for s in image["slices"]:
        name = s["source"]["name"]
        calls[name] = [n for _, n in s["entries"]]
        for n in calls[name]:
            calls[n] = [name, *calls.get(n, ())]
    # Typed calls can reach an open method.
    # Retain candidate frames so the checker can apply the actual arguments.
    for name, row in image["methods"]:
        calls[name] = [*calls.get(name, ()), *method_targets(row)]
    residents = [m["signature"]["name"] for m in image["members"] if "storageTypes" in m]
    generic = [s["name"] for s in signatures(image) if s["params"]]
    disposers = [n for r in image["records"] if (n := (r["disposer"] or "").partition("via:")[2])]
    return dict(workers=workers, calls=calls, storage=storage, residents=residents, generic=generic, disposers=disposers)


def selection_index(images, pkg):
    """Avoid decoding an unchanged dependency's physical frames to replay a pin."""
    return images.store.derive("review-inputs", pkg.key, "header", lambda: selection_inputs(images.header(pkg)))


def selection_paths(indices):
    """Keep calls leading to grants, applied storage or deferred bindings."""
    roots = {w for i in indices for w in i["workers"]}
    if not roots:
        return {}, [], []
    calls, parents = {}, {}
    for i in indices:
        for name, children in i["calls"].items():
            # A second image can extend the first supplier's method.
            calls[name] = calls[name] + children if name in calls else children
            for child in children:
                parents.setdefault(child, []).append(name)
    selected = selected_workers(parents, roots)
    paths = {n: calls.get(n, []) for n in selected}
    cleanup = [n for i in indices for n in i["disposers"] if n in selected]
    typed = selected_workers(parents, (n for i in indices for n in i["residents"])) if cleanup else set()
    return paths, [n for i in indices for n in i["generic"] if n in typed], cleanup


def review_workers(index, roots):
    paths, generic, cleanup = index
    seeds = roots & paths.keys()
    # Closed applications already carry cleanup calls. A generic caller
    # can fix one stored type while another type is still open.
    if not roots.isdisjoint(generic):
        seeds.update(cleanup)
    return selected_workers(paths, seeds)


def reviewed_imports(logical, own, imports):
    """A pin follows delegated hosts, publicly issued storage and recursive calls."""
    modules = logical.values()
    roots = {n for m in modules for n in m["core"].values()}
    roots.update(n for m in modules for methods in m["inherent"].values() for n in methods.values())
    indices = [*imports.values(), own]
    used = review_workers(selection_paths(indices), roots)
    if used or any(m["nominals"] or m["tables"] or m["codes"] or m["templates"] for m in modules):
        for key, i in imports.items():
            # The actual operands may reference storage not named in any public slot.
            if i["storage"] or not used.isdisjoint(i["workers"]) or not used.isdisjoint(i["calls"]):
                yield key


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
    elif kind in ("template", "table"):
        file = value["file"] if kind == "template" else value[0]
        if kind == "table" and value[1][0] == "private":
            return f"private table in '{file}'"
        for label, symbol in public_names(file.partition("/")[0], image.get("logical", {}), kind + "s"):
            if symbol == name:
                return f"{kind} '{file}::{label}'"
    return f"{kind} '{name}'"


def caller_signature(signature, frames):
    s = dict(signature)
    key = signature_key(s)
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


def contract_index(image, *, cached=False):
    # Saved object keys are sorted. Preserve that order in projected fields
    # and in the first diagnostic for overlapping declarations.
    def order(fields):
        return dict(sorted(fields.items())) if cached else fields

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
                frames[procedure_key(module, d)] = proc["frame"]
            elif words[0] in ("record", "resource", "variant"):
                # The source types and child selections can change without
                # any change in the stored layout.
                type_headers[declaration_name(words[1])] = words[2:]
            else:
                vocabulary.append([module["file"], words, [line["words"] for line in d["body"]]])
    clients = image.get("clientSignatures", {})
    for m in image["members"]:
        abi = m["abi"]
        if "isolated" not in abi or "byteBankWrites" not in abi:
            raise ValueError("package lacks worker isolation and bank permissions; rebuild it with the current compiler")
        if "resourceFlow" not in abi:
            raise ValueError("package lacks resource effects and wait information. Rebuild with the current compiler")
        if "clobbersFP" not in abi:
            raise ValueError("package lacks floating-point control effects. Rebuild it with the current compiler")
        if "ownerReads" not in abi or "withoutDestinations" not in abi:
            raise ValueError("package lacks owner read permissions. Rebuild it with the current compiler")
        physical = m["signature"]
        s = caller_signature(clients.get(physical["name"], physical), frames)
        if "requiredReadOnly" not in physical or "requiredReadOnly" not in s:
            raise ValueError("package lacks logical readonly admission metadata. Rebuild it with the current compiler")
        obligations = [[u["goal"], u["selectedBodies"] or None] for u in m["requirements"]]
        # A specialization may reach a private opaque helper whose safety
        # differs from the aggregate facts of the public generic.
        kind = "impl/" if s["isPrivate"] else "proc/"
        worker = [order(s), m["withoutRefusal"], m["mayFault"], m["workerSafe"], abi["readOnly"], obligations,
                  abi["isolated"], abi["byteBankWrites"], abi["resourceFlow"], abi["grants"], abi["ownerReads"],
                  abi["withoutDestinations"], abi["fp"], abi["clobbersFP"], abi["parallel"], abi["retained"]]
        if checks := abi.get("conditionalReads"):
            worker.append(checks)
        index[kind + s["name"]] = worker
    for r in image["records"]:
        name = r["name"]
        if name in type_headers:
            r = dict(r, typeHeader=type_headers[name])
        if name in field_defaults:
            r = dict(r, fieldDefaults=field_defaults[name])
        index["type/" + name] = order(r)
    for name, template in image.get("templates") or ():
        index["template/" + name] = template
    for file, scope in image.get("templateBindings", ()):
        index["templateScope/" + file] = scope
    index["vocabulary"] = vocabulary + [dict(s, source=order(caller_signature(s["source"], frames))) for s in image["slices"]]
    index["bindings"] = image["methods"]
    for name, module in image.get("logical", {}).items():
        index["module/" + name] = module
    return order(index)


def same_declaration(key, a, b):
    if a == b:
        return True
    if not key.startswith(("proc/", "impl/")):
        return False
    # Compare obligations in any discovery order. Keep the published
    # contract unchanged for clients that saved it for review.
    return (a[:5] == b[:5] and a[6:] == b[6:] and
            sorted(a[5], key=encode) == sorted(b[5], key=encode))


def vocabulary_name(row):
    if isinstance(row, dict):
        return row["source"]["name"]   # exclusive slice
    words = row[1]
    if words[:2] == ["static", "table"]:
        return words[2]
    if words[0] in ("codes", "table", "type", "domain", "bytefields", "frame"):
        return declaration_name(words[1])


def public_workers(project, modules):
    """Resolve the workers exposed by these modules, including table columns."""
    tables = {n for m in modules for n in m["tables"].values()}
    workers = {n for m in modules for n in m["core"].values()} | tables
    if tables:
        index = project.call_index
        workers.update(n for n in index.calls if n.rpartition(".")[0] in tables and n not in index.private)
    workers.update(n for m in modules for methods in m["inherent"].values() for n in methods.values())
    return workers


def public_interface(project):
    """Resolve the root's exports in either separate source units or one packed image."""
    root = project.packages[-1]
    logical = project.images.header(root).get("logical", {})
    modules = {k: m for k, m in logical.items() if m["package"] == root.identity}

    def symbols(kind):
        return {n for module in modules.values() for n in module[kind].values()}

    workers = public_workers(project, modules.values())
    types, templates = symbols("nominals"), symbols("templates")
    wanted = {"proc/" + n for n in workers} | {"type/" + n for n in types} | {"template/" + n for n in templates}
    missing = workers | types | templates | symbols("codes")
    contracts = {"module/" + k: m for k, m in modules.items()}
    public, optimization, vocabulary = {}, {}, {}
    strict = set()
    for pkg in reversed(project.packages):
        if not missing:
            break
        index = project.index(pkg, workers=workers)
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
                    public[name] = member["signature"]
                    optimization[name] = member["effects"]
                elif name in bounded:
                    public[name] = vocabulary[bounded[name]]["source"]
                else:
                    continue
                if member["abi"]["fp"]:
                    strict.add(bounded.get(name, name))
        missing.difference_update(k.split("/", 1)[1] for k in found)
        missing.difference_update(vocabulary)
    contracts["vocabulary"] = [vocabulary[n] for n in sorted(vocabulary)]
    contracts["bindings"] = public_bindings(project, public)
    return {"package": root.identity, "contracts": contracts, "modules": modules,
            **({"data": dict(data)} if (data := root.data_symbols) else {}),
            "requires_default_fp": sorted(label for label, key in public_names(root.identity, modules, "core")
                                          if key in strict),
            "optimization": optimization}


def receiver_name(key):
    """First nominal in a dispatch tuple, open receiver or family key."""
    if isinstance(key, list):
        key = key[0] if key else None
    return key.get("named", {}).get("name") if isinstance(key, dict) else key


def public_bindings(project, public):
    """Keep public methods and their constraints without exposing private targets."""
    # An image can contribute a binding even after all public names are resolved.
    if not any(d["params"] or d["isMethod"] for d in public.values()):
        return []
    providers = [project.index(p) for p in project.packages]
    declarations = {value[0]["name"]: value[0] for provider in providers for key, value in provider.items()
                    if key.startswith(("proc/", "impl/"))}
    methods = {}
    unnamed = set()
    for pkg, provider in zip(project.packages, providers):
        private = {r["name"] for key, r in provider.items() if key.startswith("type/") and r["isPrivate"]}
        if private:
            named = defining_types(project.images.header(pkg), private)
            unnamed.update(private.difference(n for n, _ in named))
        for name, row in provider["bindings"]:
            if name in public:
                methods.setdefault(name, []).append(row)

    bindings = []
    for name, rows in methods.items():
        # A dependency can extend a method or repeat a shared archive's targets.
        def entries(kind):
            return {encode(k): (k, v) for row in rows for k, v in row[kind]
                    if receiver_name(k) not in unnamed}.values()

        targets = [[types, public[target]["name"] if target in public else None]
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
        bindings.append([public[name]["name"], entry])
    return bindings


def declaration_versions(index, old, revision):
    """Track what expansion, native layout and source diagnostics can each observe."""
    def labels(record):
        if record and not record["isResource"] and (not record["isPrivate"] or record["openCases"]):
            if record["cases"]:
                return [name for name, _ in record["cases"]]
            return [f["name"] for f in record["fields"]]

    def layout(record):
        return dict(record, typeHeader=None, fieldDefaults=None, fields=[dict(f, location=None) for f in record["fields"]])

    static = old.get("static_version", 0)
    located = old.get("structure_version", 0)
    native = old.get("layout_version", located)
    prior = old.get("data", {})
    for key in index.keys() | prior.keys():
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
    return dict(data=index, static_version=static, structure_version=located, layout_version=native)


def source_revisions(image, index, previous, old, checked):
    revision = old.get("revision", 0) + 1
    changed = set(checked)
    # A reused frame can have new requirements or effects after a callee edit.
    def summaries(header):
        return {m["signature"]["name"]: (m["abi"], m["effects"], m["requirements"])
                for m in header["members"]}

    prior = summaries(previous) if previous else {}
    versions = {n: revision if n in changed or prior.get(n) != v else old["versions"][n]
                for n, v in summaries(image).items()}
    opened = old.get("opened", {})
    return dict(revision=revision, versions=versions,
                opened={n: revision if n in changed else opened.get(n, revision) for n in admission_bodies(image)},
                **declaration_versions(index, old, revision))
