"""Qualify checked procedures that Clang can inline into an FFmpeg caller."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import re
import shlex
import subprocess
import tempfile
from time import perf_counter


def declaration(package):
    """Freeze the caller contract independently of the object produced for it."""
    return {
        "feature": package.feature, "patch": package.patch,
        "callers": dict(((package.caller, package.roots), *package.additional_callers)),
        "conditions": package.caller_conditions,
        "configured": [(package.caller, flags, [root]) for flags, root in package.configured_roots]
                      + list(package.caller_features),
    }


def embed(owner, directory, native, runtime, port):
    from avutil.local_exports import embed_exports
    adapter = directory / owner.adapter
    generated = embed_exports(adapter, native, runtime, owner.macro, owner.header, owner.groups,
                              procedures=owner.procedures, value_roots=owner.value_roots,
                              asm_modules=owner.asm_modules)
    return {
        "adapter": str(adapter.resolve()),
        "checked": str(generated.resolve()),
        "modules": [{
            "source": str(source.relative_to(port)) if source.is_relative_to(port) else str(source),
            "exports": {"vive_" + name: owner.procedures.get(name, name) for name in names},
        } for source, names, _ in owner.groups],
    }


def dependencies(target, unit):
    """Read the compiler's actual input files from the first Make dependency rule."""
    rule = (target / (unit + ".d")).read_text().replace("\\\n", " ").splitlines()[0]
    _, separator, inputs = rule.partition(":")
    if not separator:
        raise ValueError(f"{unit} has no compiler dependency rule")
    return {(target / name).resolve() for name in shlex.split(inputs)}


def installed_manifest(target, unit):
    """Find the installed generations the compiler actually opened for this object."""
    depfile = target / (unit + ".d")
    if not depfile.is_file():
        return None
    inputs = dependencies(target, unit)
    paths = {ancestor.parent / "provider-delivery.json" for path in inputs for ancestor in path.parents
             if ancestor.name in ("providers", "provider-headers")}
    providers = {}
    for path in sorted(paths):
        if not path.is_file():
            continue
        for provider in json.loads(path.read_text())["providers"]:
            local = [part for part in provider.get("co_compiled", ()) if part["caller"] == unit]
            if local and not all(Path(part["checked"]).resolve() in inputs for part in local):
                continue
            # For multiple installed generations the compiler's dependency set
            # identifies the actual locally embedded implementation.
            if local or provider["feature"] not in providers:
                providers[provider["feature"]] = provider
    if any(part["caller"] == unit for provider in providers.values()
           for part in provider.get("co_compiled", ())):
        return {"providers": list(providers.values())}
    return None


def local_objects(target, units):
    """Use the configured compiler arguments so disabled code stays disabled."""
    goals = {unit + ".o" for unit in units}
    listing = subprocess.check_output(["make", "-sn", "-B", "V=1", *goals], cwd=target, text=True)
    commands = {}
    for line in listing.splitlines():
        if " -o " in line:
            words = shlex.split(line)
            output = words[words.index("-o") + 1] if "-o" in words else ""
            if output in goals:
                commands[output[:-2]] = words
    return commands


def materialized_roots(target, unit, command, scratch):
    # First preprocess with the production optimization flags. FFmpeg and
    # system headers can inspect __OPTIMIZE__ and feature macros.
    obj = scratch / (unit.replace("/", "-") + ".o")
    preprocessed = obj.with_suffix(".i")
    cmd = list(command)
    if "-MF" in cmd:
        cmd[cmd.index("-MF") + 1] = str(obj.with_suffix(".d"))
    cmd[cmd.index("-o") + 1] = str(preprocessed)
    cmd[cmd.index("-c")] = "-E"
    subprocess.run(cmd, cwd=target, check=True, stdout=subprocess.DEVNULL)
    source = next(i for i, arg in enumerate(cmd) if arg.endswith("/" + Path(unit).name + ".c")
                  or arg == Path(unit).name + ".c")
    cmd[source] = str(preprocessed)
    cmd[cmd.index("-E")] = "-c"
    cmd[cmd.index("-o") + 1] = str(obj)
    cmd.extend(("-O0", "-fno-inline", "-fno-lto"))
    compiled = subprocess.run(cmd, cwd=target, capture_output=True, text=True)
    if compiled.returncode:
        raise RuntimeError(f"{unit} qualification compile failed:\n{compiled.stderr}")
    listing = subprocess.check_output(["nm", str(obj)], text=True)
    return {words[-1].lstrip("_") for line in listing.splitlines()
            if len(words := line.split()) >= 3 and words[-2].lower() == "t"}


def qualify(target, expected, providers, jobs=1):
    """Observe emitted private root definitions from the same configured translation unit.

    Force only the qualification compile to retain ordinary inline callees.
    The optimized object may fold every one of these procedures. Its compiler
    dependencies still have to contain the specific installed checked header.
    Uncalled static inline definitions disappear from the qualification object.
    """
    by_unit = {}
    for provider in providers:
        for local in provider.get("co_compiled", ()):
            unit = local["caller"]
            if unit in expected:
                by_unit.setdefault(unit, []).append(local)
    if not by_unit:
        return {}
    commands = local_objects(target, by_unit)
    with tempfile.TemporaryDirectory() as scratch:
        def inspect(item):
            unit, entries = item
            started = perf_counter()
            deps = dependencies(target, unit)
            declared = {symbol for entry in entries for module in entry["modules"] for symbol in module["exports"]}
            required = declared & expected[unit]
            if not required:
                return unit, None
            for entry in entries:
                for key in ("adapter", "checked"):
                    path = Path(entry[key]).resolve()
                    if path not in deps:
                        raise ValueError(f"{unit}.o did not compile its {key} input {path}")
                definitions = set(re.findall(r"^static inline [^;\n]*?\b(vive_\w+)\(", Path(entry["checked"]).read_text(), re.M))
                promised = {symbol for module in entry["modules"] for symbol in module["exports"]}
                if missing := promised - definitions:
                    raise ValueError(f"{unit} generated header lacks {sorted(missing)}")

            observed = declared & materialized_roots(target, unit, commands[unit], Path(scratch))
            if observed != required:
                raise ValueError(f"{unit} calls {sorted(observed)} co-compiled roots, expected {sorted(required)}")
            return unit, {"object": str((target / (unit + ".o")).resolve()), "roots": sorted(observed),
                          "inputs": entries, "qualification_seconds": perf_counter() - started}

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            return {unit: evidence for unit, evidence in pool.map(inspect, by_unit.items()) if evidence is not None}
