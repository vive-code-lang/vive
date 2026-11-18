"""Incremental Core package admission, native compilation and linking."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import distribution
from admission import admit, public_contracts
from cache import CacheRace, Store, file_stamps, publish, stamp
from compiler import execute, package_compiler, write
from manifest import encode, lock, resolve

CORE = Path(__file__).resolve().parents[2]


def apple_target(target):
    return ("apple" in target or "darwin" in target) if target else sys.platform == "darwin"


def dylib_flags(path, flags):
    # The linker otherwise records the temporary staging path in LC_ID_DYLIB.
    overrides = {"-install_name", "-dylib_install_name"}
    if any(overrides.intersection(flag.split(",")) for flag in flags):
        return flags
    return ["-Xlinker", "-install_name", "-Xlinker", "@rpath/" + path.name, *flags]


def exported_member(pkg, image, name):
    if '.' not in name:
        return name
    module, local = name.rsplit('.', 1)
    api = image.get('logical', {}).get(pkg.identity+'/'+module, {})
    for member in api.get("functions", ()):
        if member["name"] == local:
            return member["symbol"]
    if local in api.get('core', {}):
        return api['core'][local]
    raise ValueError(f'{pkg.path}: unknown or private export {name}')


def build(args, packages, store, work, compiler, compiler_id):
    root = packages[-1]
    stats = dict(checked=[], reused=[], admitted_packages=[], refreshed_packages=[], optimized=[], objects=[], imported_bodies={},
                 linked=False, plan_rebuilt=False, packages=[p.identity for p in packages])
    images, indices, installed, body_versions, structure = admit(packages, compiler, compiler_id, store, work, stats)
    stats["check_seconds"] = time.perf_counter() - args.started
    if args.action == "check":
        return stats, None
    if args.action == "signature":
        query = dict(identity=root.identity, logical=images.header(root).get("logical", {}), entry=args.entry)
        dest = work / "signatures.json"
        compiler("signature", write(work / "signature-request", query), dest)
        return json.loads(dest.read_bytes()), None
    if args.action in ("run","inspect"):
        if not args.entry:
            raise ValueError(f"package {args.action} requires --entry MODULE.MEMBER")
        name = exported_member(root, images.header(root), args.entry) if root.modules else args.entry
        needed = images.call_index(packages).reachable([name])
        query = dict(packages=images.link_inputs(packages, needed),root=name,inputs=args.inputs)
        query["entryRanges"] = images.header(root).get("entryRanges",{}).get(name,[])
        dest = work / "observation.json"
        compiler(args.action, write(work / "inspection-request", query), dest)
        return json.loads(dest.read_bytes()), None
    if args.action == "interface":
        header = images.header(root)
        return {"package": root.identity, "contracts": public_contracts(indices[root.key], indices.values()),
                **({"modules":header["logical"]} if header.get("logical") else {}),
                "optimization": {m["signature"]["name"]: m["effects"] for m in
                                 images.header(root)["members"] if not m["signature"]["isPrivate"]}}, None
    exports = [{"name": name, "symbol": symbol, "host": True, "entryRanges": []}
               for name, symbol in sorted(root.exports.items())]
    if root.modules:
        for export in exports:
            export["name"] = exported_member(root, images.header(root), export["name"])
            export["entryRanges"] = images.header(root).get("entryRanges",{}).get(export["name"],[])
    if args.action == "pack":
        exports = [{"name": m["signature"]["name"], "symbol": m["abi"]["symbol"], "host": False, "entryRanges": []}
                   for m in images.header(root)["members"]
                   if not m["signature"]["isPrivate"] and not m["signature"]["params"] and not m["signature"]["isMethod"]]
    if not exports and args.action != "pack":
        raise ValueError(f"{root.path} needs [exports] mapping Core procedures to public C symbols")
    if len({e["symbol"] for e in exports}) != len(exports):
        raise ValueError("duplicate host export symbol")
    cc = shutil.which(args.cc)
    if not cc:
        raise ValueError(f"C compiler {args.cc!r} was not found")
    flags = ["-std=c11", "-fPIC", "-O3" if args.profile == "release" else "-O0", "-I", str(CORE / "runtime")]
    if args.thinlto:
        flags.append("-flto=thin")
    if args.target:
        flags.append("--target=" + args.target)
    flags.extend(args.cflag)
    native_config = [cc, stamp(cc), flags, platform.system(), platform.machine(),
                     os.environ.get("MACOSX_DEPLOYMENT_TARGET"), os.environ.get("SDKROOT"),
                     file_stamps(sorted((CORE / "runtime").glob("*.h")))]
    index = images.call_index(packages) if args.action == "pack" else None
    archive_workers = index.archive_workers() if index else []
    plan_base = [compiler_id, [[k,structure[k]] for k in sorted(structure)], exports, root.trusted, args.profile, archive_workers]
    output_key = encode([root.key, native_config, args.kind, args.ldflag, [str(p) for p in args.provider_object]])
    provider_stamps = file_stamps(args.provider_object)
    # Persist the exact reachable definitions from the preceding successful link.
    plan_key = encode([root.key, args.action == "pack", args.profile])
    prior = store.json("plan-reads", plan_key, {})
    def reads(names):
        return {n: body_versions.get(n) for n in names}
    valid_plan = prior.get("base") == plan_base and prior.get("versions") == reads(prior.get("versions", {}))
    selection = [plan_base, prior.get("versions"), provider_stamps, stamp(CORE / "runtime/runtime.c")]
    last = store.json("selection", output_key)
    if args.action != "pack" and not args.emit_dir and valid_plan and last == selection:
        stats["cache_hit"] = True
        return stats, output_key
    if valid_plan:
        plan = store.json("link-plan", plan_key)
    else:
        index = index or images.call_index(packages)
        needed = index.reachable(e["name"] for e in exports)
        req = dict(packages=images.link_inputs(packages, needed), exports=exports,
                   trusted=root.trusted, optimize=args.profile=="release", archiveWorkers=archive_workers,
                   objectCalls=[(name, record["calls"]) for name, (_, _, record) in installed.items() if record["calls"]])
        dest = work / "plan.json"
        compiler("plan", write(work / "link-request", req), dest)
        result = json.loads(dest.read_bytes())
        plan = result["units"]
        versions = reads(result["reads"])
        selection[1] = versions
        store.save("link-plan", plan_key, encode(plan))
        store.save("plan-reads", plan_key, encode(dict(base=plan_base, versions=versions)))
        stats["plan_rebuilt"] = True
    objects, tasks, object_keys = [], [], []
    for i, recipe in enumerate(plan):
        name = recipe["symbol"]
        key = encode([name, native_config])
        previous = store.json("recipe", key)
        obj = work / f"unit{i}.o"
        objects.append(obj)
        stats["imported_bodies"][name] = recipe["imports"]
        if previous and previous["input"] == recipe and previous["compiler"] == compiler_id:
            obj.write_bytes(store.get("object", key))
            generation = previous["generation"]
        else:
            generation = (previous or {}).get("generation", 0) + 1
            tasks.append((i, name, key, recipe, obj, generation, previous is not None))
        object_keys.append([key, generation])

    def compile_unit(task):
        i, name, key, recipe, obj, generation, had_object = task
        c = work / f"unit{i}.c"
        compiler("emit", write(work / f"unit{i}.input", recipe), c)
        code = c.read_text()
        changed = not had_object or code != store.get("c", key)
        if changed:
            execute([cc, *flags, "-c", c, "-o", obj])
        else:
            obj.write_bytes(store.get("object", key))
        if recipe["host"]:
            store.save("entry-header", key, Path(str(c) + ".h").read_bytes())
        return task, code, Path(str(c) + ".remarks").read_text(), changed

    with ThreadPoolExecutor() as pool:
        for task, code, remarks, changed in pool.map(compile_unit, tasks):
            i, name, key, recipe, obj, gen, _ = task
            if not changed:
                gen -= 1
                object_keys[i][1] = gen
            store.save("recipe", key, encode(dict(input=recipe, compiler=compiler_id, generation=gen)))
            store.save("c", key, code)
            store.save("remarks", key, remarks)
            stats["optimized"].append(name)
            if changed:
                store.save("object", key, obj.read_bytes())
                stats["objects"].append(name)
    if args.emit_dir:
        args.emit_dir.mkdir(parents=True, exist_ok=True)
        for i, ((key, _), recipe) in enumerate(zip(object_keys, plan)):
            (args.emit_dir / f"{i}.c").write_text(store.get("c", key))
        write(args.emit_dir / "units.json", [r["symbol"] for r in plan])
        write(args.emit_dir / "bounds.json", [row for key, _ in object_keys for row in store.json("remarks", key)])
    # A native object is loaded only for a reachable opaque call. Source
    # specializations and installed specializations share the same symbol.
    target = dict(triple=args.target or f"{platform.machine()}-{platform.system().lower()}",
                  flags=args.cflag, deployment=os.environ.get("MACOSX_DEPLOYMENT_TARGET"))
    compiled = {name for r in plan if not r["host"] for _, name in r["roots"]}
    requirements = {}
    for r in plan:
        callees = []
        for b in r["bodies"]:
            leaf = b["decl"].get("nativeLeaf")
            if isinstance(leaf, dict) and "linked" in leaf:
                w = leaf["linked"]
                w = w.get("worker", w)
                callees.append(w["symbol"])
        requirements[r["symbol"]] = sorted(set(callees))
    pending = [n for names in requirements.values() for n in names]
    native_deps = {}
    while pending:
        name = pending.pop()
        if name in compiled or name in native_deps:
            continue
        path, built, record = installed[name]
        if built != target:
            raise ValueError(f"{path} provides {built} objects, requested {target}")
        native_deps[name] = (distribution.object_bytes(path, record), record["calls"], record["runtime"])
        pending.extend(record["calls"])
    if args.action == "pack":
        artifacts = dict(native_deps)
        for r, (key, _) in zip(plan, object_keys):
            if not r["host"]:
                artifacts[r["symbol"]] = (store.get("object", key), requirements[r["symbol"]], r["runtime"])
        images_to_pack = [images.unit(p) for p in packages]
        payload = distribution.assemble(root, images_to_pack, artifacts, args.body, not args.no_summaries, target, lock(packages))
        return stats, payload
    for i, (name, (payload, _, _)) in enumerate(sorted(native_deps.items())):
        member = work / f"installed{i}.o"
        member.write_bytes(payload)
        objects.append(member)
        object_keys.append([name, file_stamps([installed[name][0]])])
    if any(r["runtime"] for r in plan) or any(row[2] for row in native_deps.values()):
        runtime = CORE / "runtime/runtime.c"
        runtime_key = encode([native_config, stamp(runtime)])
        runtime_obj = work / "runtime.o"
        cached = store.get("runtime", runtime_key)
        if cached is None:
            execute([cc, *flags, "-pthread", "-c", runtime, "-o", runtime_obj])
            store.save("runtime", runtime_key, runtime_obj.read_bytes())
        else:
            runtime_obj.write_bytes(cached)
        objects.append(runtime_obj)
        object_keys.append(["runtime", runtime_key])
    inputs = [object_keys, args.kind, args.ldflag, file_stamps(args.provider_object)]
    if store.json("link-inputs", output_key) != inputs:
        dest = work / "library"
        if args.kind == "static":
            execute(["ar", "rcs", dest, *objects, *args.provider_object])
        else:
            linker_flags = [x for x in flags if x.startswith(("-flto", "--target="))]
            linux = "linux" in args.target if args.target else platform.system() == "Linux"
            if linux and args.thinlto and shutil.which("ld.lld") and not any("-fuse-ld=" in f for f in args.ldflag):
                linker_flags.append("-fuse-ld=lld")
            if not args.target or "darwin" in args.target or "linux" in args.target or "apple" in args.target:
                symbols = work / "exports"
                if apple_target(args.target):
                    symbols.write_text("".join("_" + e["symbol"] + "\n" for e in exports))
                    linker_flags.extend(["-Wl,-dead_strip", "-Xlinker", "-exported_symbols_list", "-Xlinker", str(symbols)])
                elif platform.system() == "Linux" or args.target:
                    symbols.write_text("{ global: " + " ".join(e["symbol"]+";" for e in exports) + " local: *; };\n")
                    linker_flags.append("-Wl,--version-script=" + str(symbols))
            execute([cc, "-shared", *linker_flags, *objects, *args.provider_object, *args.ldflag, "-o", dest])
        store.save("library", output_key, dest.read_bytes())
        store.save("link-inputs", output_key, encode(inputs))
        stats["linked"] = True
    fragments = (store.get("entry-header", key) for recipe, (key, _) in zip(plan, object_keys) if recipe["host"])
    header = b"#pragma once\n" + b"\n".join(fragments)
    if header != store.get("public-header", output_key):
        store.save("public-header", output_key, header)
    store.save("selection", output_key, encode(selection))
    return stats, output_key


def main(args=None):
    p = argparse.ArgumentParser(prog="vive package")
    p.add_argument("action", choices=("build", "check", "interface", "signature", "lock", "pack", "run", "inspect"))
    p.add_argument("manifest", type=Path)
    p.add_argument("--cache", type=Path, default=Path(os.getenv("XDG_CACHE_HOME", Path.home()/".cache"))/"vive"/"packages")
    p.add_argument("--feature", action="append", default=[])
    p.add_argument("--entry")
    p.add_argument("--inputs", nargs="*", default=[])
    p.add_argument("--locked", action="store_true")
    p.add_argument("--profile", choices=("dev", "release"), default="release")
    p.add_argument("--target")
    p.add_argument("--thinlto", action="store_true")
    p.add_argument("--kind", choices=("static", "shared"), default="shared")
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--cflag", action="append", default=[])
    p.add_argument("--ldflag", action="append", default=[])
    p.add_argument("--provider-object", type=Path, action="append", default=[])
    p.add_argument("--emit-dir", type=Path)
    p.add_argument("--header", type=Path, help="write the library's public C declarations to this file")
    p.add_argument("--body", action="append", default=[], help="also publish this checked procedure body, or *")
    p.add_argument("--no-summaries", action="store_true", help="publish only mandatory admission facts and required bodies")
    p.add_argument("-o", "--output", type=Path)
    ns = p.parse_args(args)
    if ns.header and ns.action != "build":
        p.error("--header requires package build")
    ns.started = time.perf_counter()
    try:
        packages = resolve(ns.manifest, ns.feature)
        root = packages[-1]
        lockfile = root.path.with_name("vive.lock")
        if ns.action == "lock":
            publish(lockfile, (json.dumps(lock(packages), indent=2)+"\n").encode())
            print(lockfile)
            return 0
        if ns.locked and json.loads(lockfile.read_text()) != lock(packages):
            raise ValueError(f"{lockfile} disagrees with the selected package graph")
        binary = Path(os.environ.get("VIVE_PACKAGE_CORE", CORE / ".lake/build/bin/packageCore")).resolve()
        if not binary.is_file():
            raise ValueError(f"build the Core package compiler with 'cd {CORE} && lake build packageCore'")
        outputs = {}
        if ns.action == "build":
            suffix = ".a" if ns.kind == "static" else (".dylib" if apple_target(ns.target) else ".so")
            out = ns.output or root.path.parent / ".vive-build" / ("lib" + root.name + suffix)
            if ns.kind == "shared" and apple_target(ns.target):
                ns.ldflag = dylib_flags(out, ns.ldflag)
            outputs["library"] = out
            if ns.header:
                if ns.header.resolve() == out.resolve():
                    raise ValueError("the C header and library need distinct output paths")
                outputs["public-header"] = ns.header
        while True:
            store = Store(ns.cache)
            try:
                with tempfile.TemporaryDirectory(prefix="vive-package-") as tmp, package_compiler(binary) as compiler:
                    result, library = build(ns, packages, store, Path(tmp), compiler, [str(binary), stamp(binary)])
                expected = {kind: store.expected(kind, library) for kind in outputs}
                store.commit()
                if outputs:
                    sizes = store.publish_products(library, expected, outputs)
                    result.update(output=str(out), binary_bytes=sizes["library"])
                    if ns.header:
                        result["header"] = str(ns.header)
                break
            except CacheRace:
                continue
            finally:
                store.close()
        if ns.action == "pack":
            out = ns.output or root.path.parent / ".vive-build" / (root.name + ".vpkg")
            publish(out, library)
            result.update(output=str(out), binary_bytes=len(library))
        if ns.action not in ("interface", "signature", "run", "inspect"):
            result["seconds"] = time.perf_counter() - ns.started
        print(json.dumps(result, indent=2))
        return 0
    except (ValueError, KeyError, OSError, sqlite3.Error) as e:
        print(f"vive package: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
