"""Install each checked FFmpeg provider with its own private include directory."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
from time import perf_counter

from native_exports import locked, publish_if_changed

from .provider_delivery import declaration, embed


INCLUDE = re.compile(r'^(\s*#\s*include\s*)[<"]([^">]+)[">]', re.MULTILINE)


def entry_headers(package, port):
    """Headers that the provider asks FFmpeg or its configure probe to include."""
    names = set(package.shared_headers)
    names.update(name for name, _ in package.shared_products if name.endswith(".h"))
    namespaces = set()
    folder = port / package.directory
    for patch in [port / package.patch, *(port / name for name in package.configure_patches), *(folder / name for name in package.native_patches)]:
        for line in patch.read_text().splitlines():
            if not line.startswith("+"):
                continue
            include = INCLUDE.match(line[1:])
            if include:
                names.add(include[2])
            elif re.match(r"^\+\s*#\s*define\s+", line):
                names.update(re.findall(r'[<"]([\w./-]+\.h)[>"]', line))
            elif "CPPFLAGS" in line:
                names.update(re.findall(r"(?:^|\s)-include\s+([\w./-]+)", line))
                # FFmpeg compiles one generated source per make stem ($*).
                namespaces.update(re.findall(r'"([\w.-]+)/[^"\s]*\$\*[^"\s]*\.c"', line))
            elif re.search(r"\b(?:require(?:_headers)?|check_(?:func_)?headers|test_code)\s", line):
                names.update(re.findall(r"\b[\w./-]+\.h\b", line))
    return names, namespaces


def bound_header(header, supplemental, *search):
    """Resolve private includes relative to the installed header."""
    def replace(match):
        name = match[2]
        for directory in (header.parent, *search, supplemental.get(header, header).parent):
            target = directory / name
            if target in supplemental or target.is_file():
                return f'{match[1]}"{os.path.relpath(target, header.parent)}"'
        return match[0]
    return INCLUDE.sub(replace, supplemental.get(header, header).read_text()).encode()


def export_provider(package, directory, installed, compiler, cc, runtime, delivery):
    started = perf_counter()
    options = {"local_exports": delivery == "co-compiled"} if package.co_compiled else {}
    archive = package.library(directory, compiler, cc, runtime, **options)
    record = declaration(package)
    if package.shared_products:
        record["shared_products"] = dict(package.shared_products)
    record["external_build_seconds"] = perf_counter() - started
    started = perf_counter()
    local = [{"caller": unit, **embed(owner, directory, compiler, runtime, installed)}
             for unit, owner in package.co_compiled if delivery == "co-compiled" or owner.c_hosts]
    if local:
        record["co_compiled"] = local
        record["local_export_seconds"] = perf_counter() - started

    return record, archive


def build_standalone(package, port, link, compiler, cc, runtime):
    """Rebuild a flat installation using its selected caller linkage."""
    local = any(owner.installed_locally(link) for _, owner in package.co_compiled)
    delivery = "co-compiled" if local else "external"
    record, archive = export_provider(package, link, link, compiler, cc, runtime, delivery)
    record["archives"] = [str(archive)]
    entries, _ = entry_headers(package, port)
    record["headers"] = {name: str(link / name) for name in entries if (link / name).is_file()}
    return record


def build_provider(package, port, link, compiler, cc, runtime, delivery, incremental):
    source = port / package.directory
    installed = link / "providers" / package.feature
    directory = link / "provider-work" / package.feature if incremental else installed
    directory.mkdir(parents=True, exist_ok=True)

    record, _ = export_provider(package, directory, installed, compiler, cc, runtime, delivery)
    # Source headers that the library builder did not generate are inputs too.
    # Keep them outside the persistent work tree so edits and deletions are visible.
    fallback = {directory / path.name: path for path in source.glob("*.h") if not (directory / path.name).exists()}
    entries, namespaces = entry_headers(package, port)
    include = directory / "include"
    interface = {h.name: h for h in [*fallback, *directory.glob("*.h")]}
    interface.update({h.relative_to(include).as_posix(): h for h in include.rglob("*.h")})
    for name in entries:
        for base in (include, directory):
            if (base / name).is_file():
                interface.setdefault(name, base / name)
                break
        else:
            if (source / name).is_file():
                fallback[directory / name] = source / name
                interface[name] = directory / name

    def dest(path):
        return installed / path.relative_to(directory)

    headers = set(interface.values())
    folders = {name: directory / name for name in namespaces if (directory / name).is_dir()}
    headers.update(p for p in directory.rglob("*") if p.suffix in (".h", ".inc"))
    archives = sorted([*directory.glob("*.a"), *(directory / "lib").glob("*.a")])
    interfaces = [sidecar for a in archives if (sidecar := Path(str(a) + ".interface.json")).is_file()]
    record["headers"] = {name: str(dest(path)) for name, path in interface.items() if name in entries}
    record["namespaces"] = {name: str(dest(path)) for name, path in folders.items()}
    record["archives"] = [str(dest(a)) for a in archives]
    record["interfaces"] = [str(dest(i)) for i in interfaces]

    def publish():
        files = set(headers)
        if incremental:
            # Mirror completed products so the installed compiler interface also
            # resolves its relative file references. Cache state stays private.
            files.update(p for p in directory.rglob("*")
                         if p.is_file() and ".vive" not in p.relative_to(directory).parts)
        for path in files:
            data = bound_header(path, fallback, include, directory, source) if path in headers else path.read_bytes()
            publish_if_changed(dest(path), data)
        if incremental:
            for old in installed.rglob("*"):
                if old.is_file() and directory / old.relative_to(installed) not in files:
                    old.unlink()

    return record, publish


def public_entries(link, records):
    """Resolve all owners, including installed providers outside this edit."""
    entries = {}
    owners = {}

    def publish(record, name, path, value):
        origin = record.get("shared_products", {}).get(name, str(Path(record["patch"]).parent))
        if path in owners and owners[path] != origin:
            raise ValueError(f"ambiguous FFmpeg product {name} from {owners[path]} and {origin}")
        owners[path] = origin
        entries.setdefault(path, value)

    public = link / "provider-headers"
    records = list(records)
    for record in records:
        for name, folder in record["namespaces"].items():
            path = public / name
            if path in entries and entries[path] != Path(folder):
                raise ValueError(f"ambiguous installed include directory {name}")
            entries[path] = Path(folder)
    namespaces = dict(entries)
    for record in records:
        for name, header in record["headers"].items():
            path = public / name
            prefix, _, child = name.partition("/")
            if (directory := namespaces.get(public / prefix)) is not None:
                if directory / child != Path(header):
                    raise ValueError(f"conflicting provider namespace for {name}")
                continue
            relative = os.path.relpath(header, path.parent)
            publish(record, name, path, f'#include "{relative}"\n'.encode())
        for archive in record["archives"]:
            path = link / Path(archive).name
            publish(record, path.name, path, Path(archive))
    return entries


def install(packages, port, link, compiler, cc, runtime, jobs=1, *, delivery="external", incremental=False):
    """Install providers into a fresh generation, or refresh selected providers in place."""
    if delivery not in ("external", "co-compiled"):
        raise ValueError(f"unknown provider delivery {delivery!r}")
    link = link.resolve()
    path = link / "provider-delivery.json"
    with locked(path):
        previous = json.loads(path.read_bytes())["providers"] if incremental and path.exists() else []
        records = {r["feature"]: r for r in previous}
        pending = []
        failures = []
        with ThreadPoolExecutor(max_workers=jobs) as workers:
            results = [(p.feature, workers.submit(build_provider, p, port, link, compiler, cc, runtime,
                                                 delivery, incremental)) for p in packages]
            for feature, result in results:
                try:
                    records[feature], publish = result.result()
                    pending.append(publish)
                except Exception as error:
                    failures.append((feature, error))
            if failures:
                details = "\n".join(f"{feature}: {error}" for feature, error in failures)
                raise RuntimeError(f"FFmpeg providers failed to build:\n{details}") from failures[0][1]
            entries = public_entries(link, records.values())
            list(workers.map(lambda publish: publish(), pending))

        (link / "provider-headers").mkdir(exist_ok=True)
        for obsolete in public_entries(link, previous).keys() - entries.keys():
            obsolete.unlink(missing_ok=True)
        for destination, value in entries.items():
            if isinstance(value, bytes):
                publish_if_changed(destination, value)
            elif not destination.is_symlink() or destination.resolve() != value.resolve():
                destination.unlink(missing_ok=True)
                destination.symlink_to(os.path.relpath(value, destination.parent))
        manifest = {"delivery": delivery, "compiler": str(compiler), "cc": str(cc), "providers": list(records.values())}
        publish_if_changed(path, (json.dumps(manifest, indent=2) + "\n").encode())
        return manifest
