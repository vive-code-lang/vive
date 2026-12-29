"""Admit independent packages and index the interfaces their consumers actually used."""
from contextlib import nullcontext
from functools import cached_property
import json
import os
from pathlib import Path
import time

from . import contracts, dependencies
from .cache import file_stamps, files_current, stamp
from .compiler import write
from .images import Images, SavedFrames, admission_bodies, supplier_order
from .manifest import SDK_ROOT, closure, encode

INDEX_SOURCES = (__file__, contracts.__file__, dependencies.__file__, Path(__file__).with_name("distribution.py"))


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
    files = file_stamps([binary, *INDEX_SOURCES, *(SDK_ROOT / "runtime").glob("*.[ch]")])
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
    return dict(p.source_request(),
                templateImports=[t for d in deps for t in images.header(d).get("templates", ())],
                templateBindings=[s for d in deps for s in images.header(d).get("templateBindings", ())],
                logicalImports=list(images.logical_interfaces(deps).values()),
                imports=images.admission_paths(supplier_order(deps), full))


def source_inputs(pkg, driver):
    inputs = dict(driver=driver, sources=pkg.sources, providers=pkg.providers,
                  dependencies=[d.key for d in pkg.dependencies], dependencyNames=pkg.dependency_names,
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
        self.receipts, self.supplied = [], {}
        self._archive_generations = {}

    def declarations(self, package, image):
        index = self._indices[package.key] = contracts.contract_index(image)
        return {k: v for k, v in index.items() if not k.startswith(("proc/", "impl/"))}

    def index(self, package, *, workers=None):
        key = package.key
        if key not in self._indices:
            if workers is not None and workers.isdisjoint(self.supplied[key]):
                return self.images.store.json("admission", key)["data"]
            self._indices[key] = contracts.contract_index(self.images.header(package), cached=True)
        return self._indices[key]

    @cached_property
    def call_index(self):
        return self.images.call_index(self.packages)

    def callees(self):
        """Read incoming calls from the entire graph, even when planning a slice."""
        def collect():
            index = self.call_index
            return sorted({name for edges in (index.calls, index.methods)
                           for group in edges.values() for name in group})

        return self.images.store.derive("callees", self.packages[-1].key, "admission-graph", collect)

    def restore(self, saved, inputs):
        if saved is None or saved["inputs"] != inputs:
            return False
        self._archive_generations = {self.packages[i].key: row["generation"]
                                     for i, row in saved["receipts"] if self.packages[i].binary}
        for i, row in saved["receipts"]:
            pkg = self.packages[i]
            if (self.images.store.expected("admission", pkg.key) != row["generation"]
                    or not sources_current(pkg, row)):
                return False
        # Review and publication need the same verified file set on a cache hit.
        self.receipts = saved["receipts"]
        for i, row in self.receipts:
            self.publish(self.packages[i], row)
        return True

    def record(self, i, package, state):
        row = dict(generation=self.images.store.expected("admission", package.key), files=state["files"])
        if package.binary:
            version = state["revision"]
            bodies = {n[5:]: version for n in self.index(package) if n.startswith("proc/")}
            row.update(versions=bodies, structure_version=version, layout_version=version)
        else:
            for key in ("versions", "aliases", "structure_version", "layout_version"):
                row[key] = state[key]
        self.receipts.append([i, row])
        self.publish(package, row)

    def publish(self, package, row):
        self.images.files.update(row["files"])
        if package.binary:
            from .distribution import install

            # The previous graph compared these suppliers. After a replacement,
            # later archives may overlap it and must compare their objects again.
            if self._archive_generations.get(package.key) != row["generation"]:
                self._archive_generations.clear()
            install(self.installed, package, restored=bool(self._archive_generations))
        self.structure[package.key] = row["structure_version" if self.located else "layout_version"]
        # structure tracks each archive revision. Track the live body separately
        # when the same worker arrives through a packed reader.
        self.supplied[package.key] = row["versions"]
        for name, version in row["versions"].items():
            if not package.binary or name not in self.body_versions:
                self.body_versions[name] = [package.key, version]


def attach_metadata(image, source):
    """Carry public names and table reads through both admission and refresh."""
    for key in ("dataReads", "logical", "clientSignatures", "templates", "templateBindings", "selectorTypes"):
        if value := source.get(key):
            image[key] = value


class PackageReader:
    """Read one package against the declarations its dependencies published."""

    def __init__(self, project, visibility, ordinal, compiler, compiler_id):
        self.project, self.visibility = project, visibility
        self.images = project.images
        self.store = self.images.store
        self.package = project.packages[ordinal]
        self.scope = visibility.scopes[self.package.key]
        self.compiler, self.compiler_id = compiler, compiler_id

    def path(self, stage):
        return self.images.work / f"{self.scope.ordinal}.{stage}"

    def lookup(self, key):
        return self.visibility.lookup(self.scope, key)

    def archive(self, old, index_stamp):
        pkg = self.package
        files = file_stamps([pkg.path])
        if old.get("files") == files and old.get("index_stamp") == index_stamp:
            return old
        from .distribution import read

        _, image = read(pkg.path)
        revision = old.get("revision", 0) + 1
        state = dict(revision=revision, files=files, index_stamp=index_stamp, data=self.project.declarations(pkg, image),
                     opened=dict.fromkeys(admission_bodies(image), revision))
        self.store.save("admission", pkg.key, encode(state))
        self.images.put(pkg, image)
        return state

    def reviewed(self, image=None):
        pkg = self.package
        if not pkg.contract or not pkg.dependencies:
            return {}
        if image is None:
            own = contracts.selection_index(self.images, pkg)
            logical = self.images.logical_interfaces([pkg])
        else:
            own = contracts.selection_inputs(image)
            logical = image.get("logical", {})
        imports = {p.key: contracts.selection_index(self.images, p) for p in closure(pkg)}
        return {k: self.store.expected("header", k) for k in contracts.reviewed_imports(logical, own, imports)}

    def source(self, old, inputs):
        pkg = self.package
        manifest = str(pkg.path)
        current, moved = False, None
        if self.compiler_id == old.get("compiler") and inputs == old["inputs"]:
            if manifest == old["manifest"]:
                current = sources_current(pkg, old)
            elif old.get("local_files") and not self.project.located:
                moved = moved_files(Path(old["manifest"]).parent, pkg.path.parent, old["files"])
                if moved is not None:
                    old.update(manifest=manifest, files=moved, aliases={})
                    current = True
        uses, observed = old.get("uses", {}), old.get("native_uses", {})
        same_admission = current and all(self.lookup(k) == v for k, v in uses.items())
        reviewed = {}
        if same_admission and pkg.contract:
            # An unchanged opaque frame can delegate to another host.
            reviewed = self.reviewed()
            same_admission = reviewed == old["reviewed"]
        if same_admission and all(self.lookup("native/" + n) == v for n, v in observed.items()):
            if moved is not None and self.store.seed_status != "read":
                self.store.save("admission", pkg.key, encode(old))
            return old, {}

        previous = self.images.header(pkg) if old else None
        queries = uses.keys() | {"native/" + n for n in observed}
        deps = self.visibility.imports(self.scope, queries, reviewed)
        if same_admission:
            image = self.refresh(deps)
            state = dict(old, native_uses={n: self.lookup("native/" + n) for n in observed})
            report = {"refreshed_packages": [pkg.identity]}
        else:
            image, state, report = self.check(old, deps, queries)
            state.update(compiler=self.compiler_id, manifest=manifest, inputs=inputs)
        data = self.project.declarations(pkg, image)
        state.update(contracts.source_revisions(image, data, previous, old, report.get("checked", ())))
        self.store.save("admission", pkg.key, encode(state))
        return state, report

    def refresh(self, deps):
        """Update imported native facts without asking Core to recheck the source."""
        paths = [self.images.admission_path(self.package, full=True),
                 *self.images.admission_paths(deps)]
        dest = self.path("refreshed")
        self.compiler("refresh", write(self.path("refresh-request"), paths), dest)
        image = json.loads(dest.read_bytes())
        attach_metadata(image, self.images.header(self.package))
        self.images.put(self.package, image)
        return image

    def request(self, deps, previous, dest, full):
        # An imported table can need definitions that no caller reads.
        # Ask after expanding the current declarations.
        tables = set()

        def supply(names):
            tables.update(self.images.call_index(deps).reachable(names))
            return [dict(m, body=self.store.json("body", key))
                    for dep in deps for m, key in self.images.members(dep, names=tables) if key]

        req = source_request(self.package, deps, self.project, full=full)
        req.update(previous)
        path = write(self.path("request"), req)
        if deps and not full:
            self.compiler("admit", path, dest, supply)
        else:
            self.compiler("admit", path, dest)
        return json.loads(dest.read_bytes()), tables

    def check(self, old, deps, queries):
        """Expand the imported declarations until Core's observations are covered."""
        pkg = self.package
        frames = SavedFrames(self.store, pkg.key, old["versions"] if old.get("compiler") == self.compiler_id else {})
        previous = frames.restore(self.path("previous"))
        dest = self.path("admitted")
        full = False
        while True:
            start = time.time_ns()
            try:
                result, tables = self.request(deps, previous, dest, full)
            except ValueError:
                if full or not deps:
                    raise
                complete = closure(pkg)
                # A tabulated initializer can require checked bodies.
                full = len(complete) == len(deps)
                deps = complete
                continue
            edges = dependencies.import_edges(result, self.lookup if pkg.contract else None)
            uses, observed = dependencies.observations(result, self.lookup, edges, full, tables)
            for dep in deps:
                key = "static/" + dep.identity
                if version := self.lookup(key):
                    uses[key] = version
            image = result["image"]
            attach_metadata(image, result)
            reviewed = self.reviewed(image)
            missing = uses.keys() - queries
            missing_headers = reviewed and reviewed.keys() - {p.key for p in deps}
            if missing or missing_headers:
                queries.update(missing)
                selected = self.visibility.imports(self.scope, queries, reviewed)
                if missing_headers or len(selected) > len(deps):
                    deps = selected
                    continue
            files = file_stamps(result["files"])
            if all(st[4] <= start for st in files.values()):
                break

        cached = set(result.get("cachedBodies", ()))
        frames.save(dest, image["members"], result["memoRecords"], cached)
        self.images.put(pkg, image, cached_bodies=cached)
        state = dict(files=files, aliases=source_aliases(files, pkg.path.parent), local_files=result.get("localFiles", False),
                     edges=edges, uses=uses, native_uses=observed, reviewed=reviewed)
        report = dict(checked=result["checked"], reused=result["reused"], admitted_packages=[pkg.identity])
        return image, state, report


def reader_pool():
    from concurrent.futures import ThreadPoolExecutor

    return ThreadPoolExecutor()


def admit(packages, compiler, compiler_id, store, work, stats, *, located=False, wheel=None):
    images = Images(store, work)
    index_stamp = wheel or [stamp(path) for path in INDEX_SOURCES]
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
    visibility = dependencies.Visibility(packages, images)

    def admit_one(pair):
        idx, pkg = pair
        reader = PackageReader(project, visibility, idx, compiler, compiler_id)
        old = store.json("admission", pkg.key, {})
        if pkg.binary:
            return reader.archive(old, index_stamp), {}
        return reader.source(old, sources[idx])

    # Package dependencies determine admission order. Slots within a level
    # are independent. Publish in declaration order so a shared definition
    # keeps the same provider regardless of which reader finished first.
    levels, depth = {}, {}
    for pair in enumerate(packages):
        pkg = pair[1]
        depth[pkg.key] = max((depth[d.key] + 1 for d in pkg.dependencies), default=0)
        levels.setdefault(depth[pkg.key], []).append(pair)
    parallel = len(levels) < len(packages)
    with (reader_pool() if parallel else nullcontext()) as pool:
        for batch in levels.values():
            results = map(admit_one, batch) if len(batch) == 1 else pool.map(admit_one, batch)
            for (idx, package), (state, report) in zip(batch, list(results)):
                project.record(idx, package, state)
                visibility.publish(idx, state, project.index(package))
                for field, values in report.items():
                    stats[field].extend(values)
    store.save("admission-graph", graph_key, encode(dict(inputs=inputs, receipts=project.receipts)))
    return project
