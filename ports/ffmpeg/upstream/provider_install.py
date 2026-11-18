"""Install each checked FFmpeg provider with its own private include directory."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import shutil
from time import perf_counter

from .provider_delivery import declaration, embed


INCLUDE = re.compile(r'^(\s*#\s*include\s*)[<"]([^">]+)[">]', re.MULTILINE)


def entry_headers(package, port):
    """Headers that the provider asks FFmpeg or its configure probe to include."""
    names = set()
    namespaces = set()
    folder = port / package.directory
    for patch in [port / package.patch, *(folder / name for name in package.native_patches)]:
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
            elif re.search(r"\b(?:require(?:_headers)?|check_(?:func_)?headers)\s", line):
                names.update(re.findall(r"\b[\w./-]+\.h\b", line))
    return names, namespaces


def bind_includes(header, *search):
    """Bind private includes before the compiler searches other providers."""
    text = header.read_text()

    def replace(match):
        name = match[2]
        for directory in (header.parent, *search):
            target = directory / name
            if target.is_file():
                return f'{match[1]}"{os.path.relpath(target, header.parent)}"'
        return match[0]

    bound = INCLUDE.sub(replace, text)
    if bound != text:
        header.write_text(bound)


def install(packages, port, link, compiler, cc, runtime, jobs=1, *, delivery="external"):
    if delivery not in ("external", "co-compiled"):
        raise ValueError(f"unknown provider delivery {delivery!r}")
    public = link / "provider-headers"
    public.mkdir(exist_ok=True)
    headers = defaultdict(list)
    namespaces = defaultdict(set)
    archives = {}
    records = []
    def build(package):
        source = port / package.directory
        directory = link / "providers" / package.feature
        directory.mkdir(parents=True, exist_ok=True)
        started = perf_counter()
        package.library(directory, compiler, cc, runtime)
        record = declaration(package)
        record["external_build_seconds"] = perf_counter() - started
        if delivery == "co-compiled" and package.co_compiled:
            started = perf_counter()
            record["co_compiled"] = [{"caller": unit, **embed(owner, directory, compiler, runtime, port)}
                                     for unit, owner in package.co_compiled]
            record["local_export_seconds"] = perf_counter() - started
        for original in source.glob("*.h"):
            header = directory / original.name
            if not header.exists():
                shutil.copyfile(original, header)
        entries, make_namespaces = entry_headers(package, port)
        interface = {h.name: h for h in directory.glob("*.h")}
        include = directory / "include"
        interface.update({h.relative_to(include).as_posix(): h for h in include.rglob("*.h")})
        # Preprocessor includes may name generated .inc or .c files as well as headers.
        for name in entries:
            for base in (include, directory):
                path = base / name
                if path.is_file():
                    interface.setdefault(name, path)
                    break
        exported_dirs = {name: directory / name for name in make_namespaces if (directory / name).is_dir()}
        private = set(interface.values())
        for namespace in exported_dirs.values():
            private.update(namespace.rglob("*.h"))
        for header in private:
            bind_includes(header, include, directory, source)
        return record, source, entries, interface, exported_dirs, [*directory.glob("*.a"), *(directory / "lib").glob("*.a")]

    failures = []
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        results = [(package.feature, workers.submit(build, package)) for package in packages]
        for feature, result in results:
            try:
                record, source, entries, interface, exported_dirs, libraries = result.result()
                records.append(record)
            except Exception as error:
                failures.append((feature, error))
                continue
            for name, header in interface.items():
                headers[name].append((header, source / name, name in entries))
            for name, folder in exported_dirs.items():
                namespaces[name].add(folder)
            for archive in libraries:
                if archive.name in archives:
                    raise ValueError(f"two providers install {archive.name}: {archives[archive.name]} and {archive}")
                archives[archive.name] = archive

    if failures:
        details = "\n".join(f"{feature}: {error}" for feature, error in failures)
        raise RuntimeError(f"FFmpeg providers failed to build:\n{details}") from failures[0][1]

    # Each public spelling forwards into its owner's directory. Private headers
    # such as decode.h and stream.h can have different contents in each codec.
    for name, copies in headers.items():
        if name.split("/", 1)[0] in namespaces:
            continue
        owners = [copy for copy in copies if copy[2]]
        if not owners:
            continue
        if len({origin for _, origin, _ in owners}) != 1:
            sources = ", ".join(str(origin) for _, origin, _ in owners)
            raise ValueError(f"ambiguous FFmpeg include <{name}> from {sources}")
        entry = public / name
        entry.parent.mkdir(parents=True, exist_ok=True)
        private = os.path.relpath(owners[0][0], entry.parent)
        entry.write_text(f'#include "{private}"\n')
    for name, folders in namespaces.items():
        if len(folders) != 1:
            raise ValueError(f"ambiguous installed include directory {name}: {sorted(folders)}")
        (public / name).symlink_to(os.path.relpath(next(iter(folders)), public), target_is_directory=True)
    for name, path in archives.items():
        destination = link / name
        destination.unlink(missing_ok=True)
        destination.symlink_to(os.path.relpath(path, link))
    manifest = {"delivery": delivery, "compiler": str(compiler), "cc": str(cc), "providers": records}
    (link / "provider-delivery.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest
