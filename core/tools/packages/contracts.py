"""Project checked images into caller contracts and native revision facts."""
import json

from .compiler import write
from .images import admission_bodies


def published_edits(image, compiler, path):
    """Use the typed interface layout when a Core implementation chose its own slot names."""
    modules = list(image.get("logical", {}).values())
    if not any(mode == "edit" for module in modules for f in module["functions"] for _, mode, _ in f["params"]):
        return {}
    compiler("edit-positions", write(path, modules), path)
    return dict(json.loads(path.read_bytes()))


def bind_edits(member, client, positions):
    names = set(client.get("logicalCall", {}).get("edits", ()))
    if not names and not positions:
        return
    edited = {i for i, arg in enumerate(member["signature"]["args"]) if arg["name"] in names}
    edited.update(positions)
    declarations = [member["signature"], client]
    if member["body"] is not None:
        declarations.append(member["body"]["decl"])
    for declaration in declarations:
        for i in edited:
            arg = declaration["args"][i]
            arg["binding"] = {"edit": {"source": arg["name"]}}


def declaration_name(spelling):
    """Checked headers retain type parameters after the member name."""
    return spelling.partition("<")[0]


def contract_index(image, *, published=None):
    index = {}
    # A mode or result-order edit can change a caller's lowering without
    # changing the provider's checked physical frame.
    frames = {}
    providers = {}
    selected_fields = {}
    field_defaults = {}
    vocabulary = []
    for module in image["headers"]:
        for d in module["declarations"]:
            words = d["header"]["words"]
            if defaults := d.get("fieldDefaults"):
                name = declaration_name(words[words.index("record") + 1])
                field_defaults[name] = defaults
            proc = d.get("procedure")
            if proc:
                if words[0] != "private":
                    name = declaration_name(proc["name"])
                    frames[name] = proc["frame"]
                    if method := proc["frame"].get("providerMethod"):
                        providers.setdefault(method, set()).add("proc/" + name)
            elif words[0] == "record" and "(" in words:
                # The checked layout keeps only stored fields. Clients also
                # observe the selections in the canonical source header.
                selected_fields[declaration_name(words[1])] = words[2:]
            elif words[0] not in ("import", "record", "resource", "variant"):
                vocabulary.append([module["file"], words, [line["words"] for line in d["body"]]])
    for m in image["members"]:
        if "isolated" not in m["abi"] or "byteBankWrites" not in m["abi"]:
            raise ValueError("package lacks worker isolation and bank permissions; rebuild it with the current compiler")
        if "resourceFlow" not in m["abi"]:
            raise ValueError("package lacks resource effects and wait information. Rebuild with the current compiler")
        if "clobbersFP" not in m["abi"]:
            raise ValueError("package lacks floating-point control effects. Rebuild it with the current compiler")
        s = dict(image.get("clientSignatures", {}).get(m["signature"]["name"], m["signature"]))
        if any("requiredReadOnly" not in sig for sig in (m["signature"], s)):
            raise ValueError("package lacks logical readonly admission metadata. Rebuild it with the current compiler")
        frame = frames.get(s["name"], {})
        if logical := frame.get("logical"):
            s["logicalCall"] = logical
        if published is not None:
            bind_edits(m, s, published.get(s["name"], ()))
        for field in ("body", "labels", "locals", "location", "cold"):
            s.pop(field, None)
        s["args"] = [dict(a, location=None) for a in s["args"]]
        obligations = [[u["goal"], u.get("selectedBody")] for u in m["requirements"]]
        # A specialization may reach a private opaque helper whose safety
        # differs from the aggregate facts of the public generic.
        kind = "impl/" if s["isPrivate"] else "proc/"
        index[kind + s["name"]] = [s, m["withoutRefusal"], m["mayFault"], m["workerSafe"],
                                     m["abi"]["readOnly"], obligations, m["abi"]["isolated"], m["abi"]["byteBankWrites"],
                                     m["abi"]["resourceFlow"], m["abi"]["grants"]]
    for r in image["records"]:
        name = r["name"]
        if name in selected_fields:
            r = dict(r, selectionHeader=selected_fields[name])
        if name in field_defaults:
            r = dict(r, fieldDefaults=field_defaults[name])
        index["type/" + name] = r
    for method, candidates in providers.items():
        if public := sorted(candidates & index.keys()):
            index["provider/" + method] = public
    for name, template in image.get("templates") or ():
        index["template/" + name] = template
    index["vocabulary"] = vocabulary + image["slices"]
    index["bindings"] = image["methods"]
    for name, module in image.get("logical", {}).items():
        index["module/" + name] = module
    return index


def public_contracts(index, providers):
    """Read imported declarations only when projecting method bindings."""
    visible = {key: value for key, value in index.items() if not key.startswith("impl/")}
    if methods := index["bindings"]:
        visible["bindings"] = public_bindings(methods, providers)
    return visible


def public_bindings(methods, providers):
    """Keep public methods and their constraints without exposing private targets."""
    declarations = {key: value[0] for provider in providers for key, value in provider.items()
                    if key.startswith(("proc/", "impl/"))}
    bindings = []
    for name, row in methods:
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
    return bindings


def archive_revisions(image, revision, compiler, path):
    index = contract_index(image, published=published_edits(image, compiler, path))
    native = {m["signature"]["name"]: [m["abi"], m["effects"]] for m in image["members"]}
    return dict(revision=revision, index=index, native=native, opened=dict.fromkeys(admission_bodies(image), revision))


def declaration_versions(index, old, revision):
    """Track what expansion, native layout and source diagnostics can each observe."""
    def declarations(api):
        return {k for k in api if not k.startswith(("proc/", "impl/", "provider/"))}

    def fields(record):
        if record and not (record["isPrivate"] or record["isResource"] or record["cases"]):
            return [f["name"] for f in record["fields"]]

    def layout(record):
        return dict(record, selectionHeader=None, fieldDefaults=None, fields=[dict(f, location=None) for f in record["fields"]])

    prior = old.get("index", {})
    static = old.get("static_version", 0)
    located = old.get("structure_version", 0)
    native = old.get("layout_version", located)
    for key in declarations(index) | declarations(prior):
        before, after = prior.get(key), index.get(key)
        if before == after:
            continue
        if key.startswith("template/"):
            # Expanded procedures and types carry their own revisions.
            static = revision
            continue
        located = revision
        if key.startswith("type/"):
            if fields(before) != fields(after):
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
