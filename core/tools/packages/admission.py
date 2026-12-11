"""Admit independent packages and index the interfaces their consumers actually used."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import time

from . import dependencies, distribution
from .cache import file_stamps, files_current, stamp
from .compiler import write
from .images import Images, SavedFrames, admission_bodies
from .manifest import SDK_ROOT, closure, encode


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


def contracts(image, *, published=None):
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
                name = words[words.index("record") + 1].partition("<")[0]
                field_defaults[name] = defaults
            proc = d.get("procedure")
            if proc:
                if words[0] != "private":
                    name = proc["name"].partition("<")[0]
                    frames[name] = proc["frame"]
                    if method := proc["frame"].get("providerMethod"):
                        providers.setdefault(method, set()).add("proc/" + name)
            elif words[0] == "record" and "(" in words:
                # The checked layout keeps only stored fields. Clients also
                # observe the selections in the canonical source header.
                selected_fields[words[1].partition("<")[0]] = words[2:]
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


def source_aliases(files, root=None):
    # Redirecting either a directory or a file after a rename can change a
    # declaration's origin while os.stat still sees the same file.
    paths = {os.path.dirname(f) for f in files}
    if root is not None:
        paths.discard(str(root))
    paths.update(f for f in files if os.path.islink(f))
    return {p: resolved for p in paths if (resolved := os.path.realpath(p)) != p}


def moved_files(base, target, original):
    """Match direct files by their package-relative paths, including sibling imports."""
    moved = {}

    def direct(path, mode):
        return os.open(path, mode | os.O_NOFOLLOW | os.O_NONBLOCK)

    try:
        for path, saved in original.items():
            src = Path(path)
            dst = target / src.relative_to(base)
            if not dst.is_file():
                return None
            with open(src, "rb", opener=direct) as a, open(dst, "rb", opener=direct) as b:
                current = stamp(b.fileno())
                if stamp(a.fileno()) != saved or current[2] != saved[2]:
                    return None
                while block := a.read(65536):
                    if block != b.read(len(block)):
                        return None
                moved[str(dst)] = current
        for files in (original, moved):
            if source_aliases(files) or not files_current(files):
                return None
    except (OSError, ValueError):
        return None
    return moved


def wheel_identity(binary):
    """Match the bundled executable to a non-development wheel in its own install."""
    if SDK_ROOT.name != "vive" or binary != SDK_ROOT / "libexec/vive/bin/compiler":
        return None
    wheels = list(SDK_ROOT.parent.glob("vive_compiler-*.dist-info/WHEEL"))
    if len(wheels) != 1 or not (SDK_ROOT / "revision").is_file():
        return None
    wheel = wheels[0]
    revision = (SDK_ROOT / "revision").read_text().strip()
    if not wheel.parent.name.endswith("+g" + revision + ".dist-info"):
        return None
    tags = [s for s in wheel.read_text().splitlines() if s.startswith("Tag: ")]
    return encode([wheel.parent.name, tags]) if tags else None


def installed_wheel(store, binary, wheel):
    """Share the release identity while each observed installation stays unchanged."""
    if wheel is None:
        return None
    files = file_stamps([binary, __file__, dependencies.__file__,
                         *(SDK_ROOT / "runtime").glob("*.[ch]")])
    root = str(SDK_ROOT)
    saved = store.json("sdk-files", root)
    if saved is not None:
        return wheel if saved == files else None
    previous = store.get("sdk-root", wheel)
    if previous:
        before = store.json("sdk-files", previous)

        def sizes(base, stamps):
            return {Path(p).relative_to(base): s[2] for p, s in stamps.items()}

        if sizes(previous, before) != sizes(root, files):
            return None
        # The wheel identifies its executable. For available driver and runtime
        # sources, also use the existing exact comparison between checkouts.
        del before[str(Path(previous) / binary.relative_to(SDK_ROOT))]
        if Path(previous).is_dir() and moved_files(Path(previous), SDK_ROOT, before) is None:
            return None
    store.save("sdk-root", wheel, root)
    store.save("sdk-files", root, encode(files))
    return wheel


def source_request(p, deps, project, *, full):
    images = project.images
    modules = {k: v for d in deps for k, v in project.index(d).items() if k.startswith("module/")}
    return dict(identity=p.identity, directory=str(p.path.parent), sources=p.sources, templates=p.templates,
                contract=p.contract, logicalModules=p.modules, providers=sorted(p.providers.items()),
                dataSymbols=p.data_symbols, logicalImports=list(modules.values()),
                templateImports=[t for d in deps for t in images.header(d).get("templates", ())],
                imports=[images.admission_path(d, full) for d in deps])


def source_inputs(pkg, driver):
    inputs = dict(driver=driver, sources=pkg.sources, providers=pkg.providers,
                  dependencies=[d.key for d in pkg.dependencies], templates=pkg.templates,
                  modules=pkg.modules, contract=file_stamps([pkg.path.parent / pkg.contract]) if pkg.contract else None)
    if symbols := pkg.data_symbols:
        inputs["dataSymbols"] = symbols
    return inputs


def sources_current(pkg, state):
    return (files_current(state["files"]) and
            (pkg.binary or source_aliases(state["files"], pkg.path.parent) == state["aliases"]))


class CheckedPackages:
    """Checked definitions, layout versions and native providers in dependency order."""

    def __init__(self, packages, images, located):
        self.packages, self.images, self.located = packages, images, located
        self._indices, self.installed, self.body_versions, self.structure = {}, {}, {}, {}
        self.receipts = []

    def index(self, package):
        # Public interface and program queries may need declarations even
        # when the ordered graph and all its admissions remain unchanged.
        if package.key not in self._indices:
            self._indices[package.key] = self.images.store.json("admission", package.key)["index"]
        return self._indices[package.key]

    def restore(self, saved, inputs):
        if saved is None or saved["inputs"] != inputs:
            return False
        for i, row in saved["receipts"]:
            pkg = self.packages[i]
            if (self.images.store.expected("admission", pkg.key) != row["generation"]
                    or not sources_current(pkg, row)):
                return False
        for i, row in saved["receipts"]:
            self.publish(self.packages[i], row)
        return True

    def record(self, i, package, state):
        self._indices[package.key] = state["index"]
        row = dict(generation=self.images.store.expected("admission", package.key), files=state["files"])
        if package.binary:
            version = state["revision"]
            bodies = {n[5:]: version for n in state["index"] if n.startswith("proc/")}
            row.update(versions=bodies, structure_version=version, layout_version=version)
        else:
            for key in ("versions", "aliases", "structure_version", "layout_version"):
                row[key] = state[key]
        self.receipts.append([i, row])
        self.publish(package, row)

    def publish(self, package, row):
        self.images.files.update(row["files"])
        if package.binary:
            distribution.install(self.installed, package)
        self.structure[package.key] = row["structure_version" if self.located else "layout_version"]
        self.body_versions.update((name, [package.key, v]) for name, v in row["versions"].items())


def admit(packages, compiler, compiler_id, store, work, stats, *, located=False, wheel=None):
    images = Images(store, work)
    index_stamp = wheel or [stamp(__file__), stamp(dependencies.__file__)]
    project = CheckedPackages(packages, images, located)
    if not packages:
        return project
    # Only the same ordered dependency graph can reuse its visibility checks.
    # A changed input or admission goes through the selective reader below.
    graph_key = packages[-1].key
    sources = [None if p.binary else source_inputs(p, index_stamp) for p in packages]
    inputs = [compiler_id, index_stamp, [[p.key, str(p.path), src] for p, src in zip(packages, sources)]]
    if project.restore(store.json("admission-graph", graph_key), inputs):
        return project
    visibility = dependencies.Visibility(packages)

    def admit_one(pair):
        idx, p = pair
        checked, reused, admitted, refreshed = [], [], [], []
        if p.binary:
            old = store.json("admission", p.key, {})
            files = file_stamps([p.path])
            if old.get("files") != files or old.get("index_stamp") != index_stamp:
                _, image = distribution.read(p.path)
                index = contracts(image, published=published_edits(image, compiler, work / f"edits-{idx}.json"))
                revision = old.get("revision", 0) + 1
                old = dict(files=files, index_stamp=index_stamp, index=index, native=native_facts(image),
                           opened={n: revision for n in admission_bodies(image)}, revision=revision)
                store.save("admission", p.key, encode(old))
                images.put(p, image)
            return checked, reused, admitted, refreshed, old
        old = store.json("admission", p.key, {})
        manifest = str(p.path)
        inputs = sources[idx]
        same_inputs = False
        moved = None
        local_files = old.get("local_files", False)
        if compiler_id == old.get("compiler") and inputs == old["inputs"]:
            if manifest == old["manifest"]:
                same_inputs = sources_current(p, old)
            elif local_files and not located:
                moved = moved_files(Path(old["manifest"]).parent, p.path.parent, old["files"])
                if moved is not None:
                    old.update(manifest=manifest, files=moved, aliases={})
                    same_inputs = True
        scope = visibility.scopes[p.key]

        def lookup(key):
            return visibility.lookup(scope, key)

        uses = old.get("uses", {})
        observed = old.get("native_uses", {})
        same_admission = same_inputs and all(lookup(k) == v for k, v in uses.items())
        same_native = same_admission and all(lookup("native/" + n) == v for n, v in observed.items())
        edges = old.get("edges", ())
        opened = old.get("opened", {})
        if same_native:
            updated = old
            if moved is not None and store.seed_status != "read":
                store.save("admission", p.key, encode(updated))
        else:
            queries = uses.keys() | {"native/" + n for n in observed}
            deps = visibility.imports(scope, queries)
            if same_admission:
                cached_bodies = ()
                paths = [images.admission_path(p, full=True), *[images.admission_path(d) for d in deps]]
                dest = work / f"{idx}.refreshed"
                compiler("refresh", write(work / f"{idx}.refresh-request", paths), dest)
                image = json.loads(dest.read_bytes())
                if data_reads := images.header(p).get("dataReads"):
                    image["dataReads"] = data_reads
                if templates := images.header(p).get("templates"):
                    image["templates"] = templates
                if logical := images.header(p).get("logical"):
                    image["logical"] = logical
                    image["clientSignatures"] = images.header(p).get("clientSignatures", {})
                    image["entryRanges"] = images.header(p).get("entryRanges", {})
                    image["entryNames"] = images.header(p)["entryNames"]
                files, uses = old["files"], old["uses"]
                observed = {n: lookup("native/" + n) for n in observed}
                refreshed = [p.identity]
            else:
                frames = SavedFrames(store, p.key, old.get("compiler") == compiler_id)
                previous = frames.restore(work / f"{idx}.previous")
                dest = work / f"{idx}.admitted"

                def check(full):
                    # An imported table can need definitions that no caller
                    # reads. Ask after expanding the current declarations.
                    tables = set()

                    def supply(names):
                        tables.update(images.call_index(deps).reachable(names))
                        return [dict(m, body=store.json("body", key))
                                for dep in deps for m, key in images.members(dep, names=tables) if key]

                    req = source_request(p, deps, project, full=full)
                    req.update(previous)
                    path = write(work / f"{idx}.request", req)
                    if deps and not full:
                        compiler("admit", path, dest, supply)
                    else:
                        compiler("admit", path, dest)
                    return json.loads(dest.read_bytes()), tables

                full = False
                while True:
                    start = time.time_ns()
                    try:
                        result, tables = check(full)
                    except ValueError:
                        if full or not deps:
                            raise
                        queries.update(dependencies.import_hints(p))
                        selected = visibility.imports(scope, queries)
                        if len(selected) > len(deps):
                            deps = selected
                        else:
                            complete = closure(p)
                            # A tabulated initializer can require checked bodies.
                            full = len(complete) == len(deps)
                            deps = complete
                        continue
                    edges = dependencies.import_edges(result)
                    uses, observed = dependencies.observations(result, lookup, edges, full, tables)
                    for dep in deps:
                        key = "static/" + dep.identity
                        if version := lookup(key):
                            uses[key] = version
                    # Builtins and short module names can resolve differently
                    # when another scoped provider supplies a queried spelling.
                    missing = uses.keys() - queries
                    if missing:
                        queries.update(missing)
                        selected = visibility.imports(scope, queries)
                        if len(selected) > len(deps):
                            deps = selected
                            continue
                    files = file_stamps(result["files"])
                    if all(st[4] <= start for st in files.values()):
                        break
                local_files = result.get("localFiles", False)
                checked, reused, admitted = result["checked"], result["reused"], [p.identity]
                image = result["image"]
                if data_reads := result.get("dataReads"):
                    image["dataReads"] = data_reads
                if templates := result["templates"]:
                    image["templates"] = templates
                cached_bodies = set(result.get("cachedBodies", ()))
                if result["logical"]:
                    image["logical"] = result["logical"]
                    image["clientSignatures"] = result["clientSignatures"]
                    image["entryRanges"] = result["entryRanges"]
                    image["entryNames"] = result["entryNames"]
                frames.save(dest, image["members"], result["memoRecords"], cached_bodies)
            revision = old.get("revision", 0) + 1
            images.put(p, image, cached_bodies=cached_bodies)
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
            opened = {n: revision if n in changed_procs else opened.get(n, revision) for n in admission_bodies(image)}
            updated = dict(compiler=compiler_id, manifest=manifest, inputs=inputs, files=files,
                           aliases=source_aliases(files, p.path.parent), local_files=local_files,
                           opened=opened, index=index,
                           versions=versions, summaries=summaries, uses=uses, native_uses=observed,
                           edges=edges, revision=revision, **declaration_versions(index, old, revision))
            store.save("admission", p.key, encode(updated))
        return checked, reused, admitted, refreshed, updated

    # Package dependencies determine admission order. Slots within a level
    # are independent. Publish in declaration order so a shared definition
    # keeps the same provider regardless of which reader finished first.
    levels, depth = {}, {}
    for pair in enumerate(packages):
        pkg = pair[1]
        depth[pkg.key] = max((depth[d.key] + 1 for d in pkg.dependencies), default=0)
        levels.setdefault(depth[pkg.key], []).append(pair)
    with ThreadPoolExecutor() as pool:
        for batch in levels.values():
            results = map(admit_one, batch) if len(batch) == 1 else pool.map(admit_one, batch)
            for (idx, package), (checked, reused, admitted, refreshed, state) in zip(batch, list(results)):
                project.record(idx, package, state)
                visibility.publish(idx, state)
                stats["checked"].extend(checked)
                stats["reused"].extend(reused)
                stats["admitted_packages"].extend(admitted)
                stats["refreshed_packages"].extend(refreshed)
    store.save("admission-graph", graph_key, encode(dict(inputs=inputs, receipts=project.receipts)))
    return project
