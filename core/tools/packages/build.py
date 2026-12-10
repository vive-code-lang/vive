"""Incremental Core package admission, native compilation and linking."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from hashlib import sha256
from itertools import pairwise
import json
import math
import os
from pathlib import Path
import platform
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parent))
import distribution
import planning
from admission import admit, installed_wheel, public_contracts, source_request, wheel_identity
from cache import CacheRace, Store, file_stamps, publish, stamp
from native_build_inputs import publish_if_changed, read_dependencies
from compiler import execute, package_compiler, write
from manifest import SDK_ROOT, STDLIB, encode, exported_member, lock, manifest_path, resolve
import c_abi
from regions import Regions

CORE = SDK_ROOT
GENERATED_INPUT = ("-x", "c", "-")


def code_number(n):
    return str(n) if n < 2**63 else hex(n)


def code_string(encoded):
    # A fixed-width octal escape cannot consume a following digit.
    return '"' + ''.join(chr(b) if 32 <= b < 127 and b not in b'"?\\'
                         else f'\\{b:03o}' for b in bytes.fromhex(encoded)) + '"'


def code_attribute(ty, value):
    if ty == "bytes":
        return code_string(value)
    if ty in ("f32", "f64"):
        # The checked header contains IEEE bits. Binary32 widens exactly
        # here and a hexadecimal literal keeps that value in C and C++.
        single = ty == "f32"
        raw = int(value).to_bytes(4 if single else 8, "little")
        number, = struct.unpack("<f" if single else "<d", raw)
        if math.isinf(number):
            return ("-" if number < 0 else "") + ("HUGE_VALF" if single else "HUGE_VAL")
        return number.hex() + ("f" if single else "")
    return code_number(int(value))


def code_rows(body, *, names_only=False):
    head = body[0]["words"]
    if head[0] == "columns" and any(":" in field for field in head[1:]):
        types = [field.split(":")[1] for field in head[1:]]
        for n, row in enumerate(body[1:]):
            name, *values = row["words"]
            attrs = () if names_only else [code_attribute(ty, v) for ty, v in zip(types, values, strict=True)]
            yield name, code_number(n), *attrs
    else:
        for i, member in enumerate(name for row in body for name in row["words"]):
            name, _, ordinal = member.partition("=")
            yield name, code_number(int(ordinal) if ordinal else i)


def expand_exports(root, images):
    """Select procedures from checked root catalogs, before planning any native units."""
    wanted = {name.partition("::*")[0] for name in root.exports if "::*" in name}
    if not wanted:
        return root
    image = images.header(root)
    public = {m["signature"]["name"] for m in image["members"] if not m["signature"]["isPrivate"]}
    catalogs = {}
    for module in image["headers"]:
        for decl in module["declarations"]:
            words = decl["header"]["words"]
            if words[0] == "codes" and words[1] in wanted:
                catalogs[words[1]] = [row[0] for row in code_rows(decl["body"], names_only=True)]
    if missing := wanted - catalogs.keys():
        raise ValueError(f"{root.path}: unknown export catalog {min(missing)!r}")
    exports, expanded = {}, {}
    for name, symbol in root.exports.items():
        family, select, suffix = name.partition("::*")
        if select:
            prefix = symbol.removesuffix(name)
            names = (key + suffix for key in catalogs[family])
            batch = [(n, prefix + n) for n in names if not suffix or n in public]
            expanded[symbol] = [s for _, s in batch]
        else:
            batch = [(name, symbol)]
        for n, s in batch:
            if n in exports:
                raise ValueError(f"{root.path}: duplicate exported procedure {n!r}")
            exports[n] = s
    placement = {k: [name for s in getattr(root, k) for name in expanded.get(s, (s,))]
                 for k in ("inline", "local", "call_sites", "bound_calls")}
    return replace(root, exports=exports, **placement)


CODE_PROJECTIONS = b"""\
#ifndef VV_CODE_PROJECTIONS
#define VV_CODE_PROJECTIONS
#define VV_CODE_FIRST(value, ...) value
#define VV_CODE_MEMBER(name, ...) name = VV_CODE_FIRST(__VA_ARGS__, 0),
#define VV_CODE_NAME(name, ...) #name,
#define VV_CODE_VALUE(name, index, value) value,
#define VIVE_MEMBERS(family) VIVE_CODES_##family(VV_CODE_MEMBER)
#define VIVE_NAMES(family) VIVE_CODES_##family(VV_CODE_NAME)
#define VIVE_VALUES(family) VIVE_CODES_##family(VV_CODE_VALUE)
#endif
"""


CPP_KEYWORDS = frozenset("""
alignas alignof and and_eq asm auto bitand bitor bool break case catch char char16_t char32_t
char8_t class co_await co_return co_yield compl concept const const_cast consteval constexpr
constinit continue decltype default delete do double dynamic_cast else enum explicit export extern
false float for friend goto if inline int long mutable namespace new noexcept not not_eq nullptr
operator or or_eq private protected public register reinterpret_cast requires restrict return short
signed sizeof static static_assert static_cast struct switch template this thread_local throw true
try typedef typeid typeof typeof_unqual typename union unsigned using virtual void volatile wchar_t while xor xor_eq
""".split())


def cpp_name(name):
    return (name.isascii() and name.isidentifier() and name[0].isalpha()
            and "__" not in name and name not in CPP_KEYWORDS)


def cpp_types(types):
    # Declaration extents name public objects and C carriers. Escaped
    # compound labels start with a digit. Their C names remain available.
    aliases, values = [], []
    for ty in types:
        _, kind, name = ty.split("_", 2)
        if not cpp_name(name):
            continue
        if kind == "obj":
            aliases.append(f"#ifndef {name}\nusing {name} = ::{ty};\n#endif")
        elif kind in ("owned", "snapshot"):
            values.append(f"#ifndef {name}\nusing {name} = ::vv_val_{name};\n#endif")
    if values:
        aliases.extend(["#if defined(VIVE_CPP_SPANS) && __cplusplus >= 202002L", *values, "#endif"])
    if not aliases:
        return b""
    return ("\n#if defined(VIVE_CPP_NAMES) && defined(__cplusplus) && __cplusplus >= 201703L\n"
            "namespace vive::types {\n" + "\n".join(aliases) + "\n}\n#endif\n").encode()


def cpp_functions(package, exports):
    if not cpp_name(package):
        return b""
    members = [f"#ifndef {name}\nVV_CPP_FUNCTION({name}, {symbol})\n#endif"
               for name, symbol in sorted(exports.items()) if cpp_name(name)]
    if not members:
        return b""
    # Look up the selected entry at the first use in each translation unit.
    # A deduced member type would instantiate unused workers in debug builds.
    return (f"""
#if defined(VIVE_CPP_NAMES) && defined(VIVE_CPP_SPANS) && __cplusplus >= 202002L && !defined({package})
extern "C++" {{ namespace vive {{
namespace {{ template<auto F> constexpr auto entry_address(); }}
namespace functions {{ namespace {{
#define VV_CPP_FUNCTION(name, symbol) static constexpr decltype(::vive::borrowed::symbol)& name = *_select<&::vive::borrowed::symbol>();
template<class = void> class _functions_{package} {{
  template<auto F> static constexpr auto _select() {{
    if constexpr (requires {{ ::vive::entry_address<F>(); }}) return ::vive::entry_address<F>();
    else return F;
  }}
public:
""" + "\n".join(members) + f"""
}};
#undef VV_CPP_FUNCTION
using {package} = _functions_{package}<>;
}} }} }} }}
#endif
""").encode()


def code_enum(header, rows):
    """Expose exactly the C projection when every C++ identifier is available."""
    _, family, _, macro = header["words"]
    names = [family] + [row[0] for row in rows]
    if not all(map(cpp_name, names)):
        return
    # Shared imports name one declaration. Different providers must not
    # silently choose each other's enum based on include order.
    guard = f'VV_ENUM_{header["file"].encode().hex()}_{family}'
    available = " && ".join(f"!defined({n})" for n in [guard, *names])
    largest = max(int(row[1], 0) for row in rows)
    # All C++ targets can represent values up to 32767 as int.
    width = f"\n#if INT_MAX < {hex(largest)}\n : ::uint64_t\n#endif\n" if largest > 32767 else " "
    return (f"#if {available}\n#define {guard}\n"
            f"enum class {family}{width}{{ {macro}(VV_CODE_MEMBER) }};\n#endif")


def row_macro(name, rows):
    used = {cell for row in rows for cell in row[:2] if cell.startswith('ITEM')}
    parameter = "ITEM"
    while parameter in used:
        parameter += "_"
    lines = [f"#define {name}({parameter})"]
    lines.extend(f"  {parameter}({', '.join(row)})" for row in rows)
    return (" \\\n".join(lines) + "\n").encode()


def code_macros(headers):
    enums = []
    tables = []
    first = True
    for module in headers:
        for declaration in module["declarations"]:
            words = declaration["header"]["words"]
            if words[:1] != ["codes"] or len(words) != 4:
                continue
            if first:
                yield CODE_PROJECTIONS
                first = False
            rows = list(code_rows(declaration["body"]))
            if any(v in ("HUGE_VALF", "HUGE_VAL", "-HUGE_VALF", "-HUGE_VAL") for row in rows for v in row[2:]):
                yield b"#include <math.h>\n"
            yield row_macro(words[3], rows)
            tables.append((words[1], words[3], str(len(rows)), str(len(rows[0]) - 2)))
            if enum := code_enum(declaration["header"], rows):
                enums.append(enum)
    macros = {table[1] for table in tables}
    if tables and "VIVE_CODE_TABLES" not in macros:
        name = "VV_CODE_TABLE_LIST"
        while name in macros:
            name += "_"
        yield b"#ifdef VIVE_CODE_TABLES\n"
        yield row_macro(name, tables)
        yield f"VIVE_CODE_TABLES({name})\n#undef {name}\n#endif\n".encode()
    if enums:
        yield ("#if defined(VIVE_CPP_NAMES) && defined(__cplusplus) && __cplusplus >= 201703L\n"
               "#include <limits.h>\n#include <stdint.h>\nnamespace vive::codes {\n" +
               "\n".join(enums) + "\n}\n#endif\n").encode()


GENERATED_HEADER = b"/* Generated package header by Vive. */\n"
GENERATED_UNIT = b"/* Generated by Vive. */\n"
SPLIT_HEADER = GENERATED_HEADER + b"#pragma once\n"


def inline_path(origin, root):
    package, source = origin["package"], origin["path"]
    prefix = "" if package == root else "@" + quote(package, safe="@") + "/"
    path = Path(source)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"expected a package-relative source, got {source!r}")
    path = Path(quote(source)).with_suffix(".h")
    # Quoted includes in the body must still resolve to the runtime.
    if (CORE / "runtime" / path.name).is_file():
        path = path.with_name("@" + path.name)
    return "inline/" + prefix + path.as_posix()


def share_types(first, fragment, extents, begin=0, end=None, shared=None):
    """Keep the first public declaration, in dependency order, for each C type.

    Each extent lies outside the entry guard and keeps its own type guard.
    Retain a different layout with the same name so C still diagnoses it.
    """
    pieces = []
    pos = begin
    for extent in extents:
        name = extent["name"]
        start, stop = extent["start"], extent["stop"]
        declaration = fragment[start:stop]
        previous = first.get(name)
        if previous is None and shared:
            previous = shared.get(name)
        if previous == declaration:
            pieces.append(fragment[pos:start])
            pos = stop
        elif previous is None:
            first[name] = declaration
    if not pieces:
        return fragment[begin:end]
    pieces.append(fragment[pos:end])
    return b"".join(pieces)


def split_headers(entries, codes, store, origin_of, root, data, functions):
    declarations, bodies, first = [], {}, {}
    for _, key, extents in sorted(entries):
        fragment = store.get("entry-header", key)
        splits = store.json("recipe", key).get("inline_offsets", [])
        # Both sets of byte offsets come from the writer in emission order.
        index = 0
        parts = [(None, 0), *splits, (None, len(fragment))]
        for (name, start), (_, stop) in pairwise(parts):
            begin = index
            while index < len(extents) and extents[index]["start"] < stop:
                index += 1
            part = fragment, extents[begin:index], start, stop
            if name is None:
                declarations.append(share_types(first, *part))
            else:
                path = inline_path(origin_of(name), root)
                bodies.setdefault(path, []).append(part)
    headers = {"package-decls.h": SPLIT_HEADER + data + b"\n".join([*declarations, *codes]) + cpp_types(first) + functions}
    umbrella = ['#pragma once', '#include "package-decls.h"']
    for path, fragments in sorted(bodies.items()):
        # Load declarations before any function-like macros, in any include order.
        prefix = "../" * path.count("/")
        include = f'#include "{prefix}package-decls.h"\n'.encode()
        # Siblings can be included independently. Only package-decls.h
        # and earlier fragments in this header dominate each inline body.
        visible = {}
        text = (share_types(visible, *fragment, shared=first) for fragment in fragments)
        headers[path] = SPLIT_HEADER + include + b"\n".join(text) + cpp_types(visible)
        umbrella.append(f'#include "{path}"')
    headers["package.h"] = ("\n".join(umbrella) + "\n").encode()
    return headers


def apple_target(target):
    return ("apple" in target or "darwin" in target) if target else sys.platform == "darwin"


def dylib_flags(path, flags):
    # The linker otherwise records the temporary staging path in LC_ID_DYLIB.
    overrides = {"-install_name", "-dylib_install_name"}
    if any(overrides.intersection(flag.split(",")) for flag in flags):
        return flags
    return ["-Xlinker", "-install_name", "-Xlinker", "@rpath/" + path.name, *flags]


def resolve_reborrows(exports, headers):
    """Use public carrier positions on both sides of a separately compiled call."""
    pending = {e["name"] for e in exports if e["boundCall"]}
    if not pending:
        return
    positions = {}
    for image in headers:
        for member in image["members"]:
            sig = member["signature"]
            name = sig["name"]
            if name not in pending:
                continue
            labels = image.get("entryNames", {}).get(name)
            if labels is None:
                source = dict(sig["sourceSlots"])
                labels = [source.get(s["name"], s["name"]) for s in sig["args"]]
            positions[name] = {label: i for i, label in enumerate(labels) if sig["args"][i]["live"]}
    for e in exports:
        if names := e["boundCall"]:
            inputs = positions[e["name"]]
            if unknown := set(names) - inputs.keys():
                raise ValueError(f"{e['symbol']}: unknown reborrow input {min(unknown)!r}")
            e["boundCall"] = sorted({inputs[name] for name in names})


def local_entry(member):
    return dict(name=member["signature"]["name"], symbol=member["abi"]["symbol"], host=False,
                localBodies=True, callSite=False, boundCall=None, headerInline=False, entryRanges=[])


def placement(root, images, local, inline, packages):
    """Resolve file and worker boundaries against this build's physical sources."""
    shared = {key for key in root.separate if "#" in key}
    sources = {root.identity + "/" + path: [] for path in root.separate if "#" not in path}
    units = local | shared
    scoped = {key: [n if "#" in n else key.partition("#")[0] + "#" + n for n in names]
              for key, names in root.inline_in.items()}
    grouped = {key for group in root.together for key in group}
    local_keys = units | inline | scoped.keys() | grouped
    callees = {target for names in scoped.values() for target in names}
    selectors = local_keys | callees
    if not selectors and not sources:
        return [], {}, set(), {}, []
    found = {}

    def resolve(pkg, wanted):
        for member in images.header(pkg)["members"]:
            sig = member["signature"]
            if sig["origin"] in sources:
                sources[sig["origin"]].append(sig["name"])
            if not wanted:
                continue
            path = sig["origin"].removeprefix(root.identity + "/")
            key = path + "#" + (sig["sourceName"] or sig["name"])
            if key not in wanted:
                continue
            if key in found or sig["params"] or sig["isMethod"] or sig["nativeLeaf"]:
                raise ValueError(f"{root.path}: native placement needs one concrete procedure for {key}")
            found[key] = local_entry(member)

    resolve(root, selectors)
    # A scoped hint can name a worker in a dependency by its complete
    # origin. The root and placement boundaries still resolve locally.
    imported = callees - local_keys - found.keys()
    providers = {key.partition("/")[0] for key in imported}
    for pkg in packages:
        if pkg.identity in providers:
            resolve(pkg, imported)
    if missing := selectors - found.keys():
        key = min(missing)
        for option, keys in (("inline_in", scoped.keys() | callees), ("inline", inline), ("separate", shared), ("local", local), ("together", grouped)):
            if key in keys:
                raise ValueError(f"{root.path}: unknown native.{option} worker {key}")
    for origin, names in sources.items():
        if not names:
            raise ValueError(f"{root.path}: unknown native.separate source {origin}")
        names.sort()
    # The planner sees rebased worker symbols. The cache also needs the
    # corresponding logical name if a body moves between source files.
    for key in sorted(shared):
        worker = found[key]
        sources[worker["symbol"]] = [worker["name"]]

    def symbols(keys):
        return {found[k]["symbol"] for k in keys}

    by_root = {found[k]["symbol"]: symbols(names) for k, names in scoped.items()}
    together = [[found[k]["symbol"] for k in group] for group in root.together]
    return [found[key] for key in sorted(units)], sources, symbols(inline), by_root, together


def local_definitions(members, link, selected, by_root):
    """Select per recipe, even when several hosts share one physical object."""
    if not selected and not by_root:
        return []
    requests = []
    for name in members:
        entry = link["units"][name]
        root = entry["root"]
        scoped = by_root.get(root, ())
        if not selected and not scoped:
            continue
        bodies = {n for n in entry["uses"]["bodies"]
                  if n in scoped or (n != root and n in selected)}
        if bodies:
            requests.append((name, sorted(bodies)))
    return requests


def exclusive_frames(exports, workers, separate, images, packages):
    """Use the complete source index, even when the next plan selects a slice."""
    local = {e["name"] for e in workers if e["localBodies"]}
    hosts = Counter(e["name"] for e in exports)
    roots = {e["name"] for e in exports if e["boundCall"] and not e["headerInline"] and
             (e["localBodies"] or e["name"] in local) and hosts[e["name"]] == 1}
    if not roots:
        return None
    index = images.call_index(packages)
    for targets in (index.calls, index.methods, separate):
        for names in targets.values():
            roots.difference_update(names)
    for e in exports:
        if e["name"] in roots:
            e["frameOnly"] = True
    return index


def archive_relocations(packages, images, installed):
    """Select checked adapters referenced but deliberately left out of native archives."""
    missing = {n for _, _, obj in installed.values() for n in obj["calls"]} - installed.keys()
    if not missing:
        return []
    return [local_entry(m) for pkg in packages for m in images.header(pkg)["members"]
            if m["abi"]["symbol"] in missing]


def unit_filename(symbol):
    return "unit_" + sha256(symbol.encode()).hexdigest() + ".c"


def loop_report(link, plan, recipes, entry, packages, images, linked, store, work, compiler, identity, separate):
    # Follow the selected export only after planning the whole library.
    # Removing other roots before planning could change worker placement.
    files = {name: unit_filename(obj["symbol"]) for obj in plan
             for name in obj.get("members", [obj["symbol"]])}
    pending = [entry] if entry else list(files)
    units, paths, relevant = {}, [], set()
    while pending:
        name = pending.pop()
        if name in units:
            continue
        if name in files:
            unit = link["units"][name]
            units[name] = {key: unit[key] for key in ("root", "host", "imports", "calls")}
            units[name]["file"] = files[name]
            path = work / f"loops-{len(paths)}.input"
            recipes.write(path, [name])
            paths.append(str(path))
            relevant.add(unit["root"])
            relevant.update(unit["uses"]["bodies"])
            relevant.update(unit["imports"])
        else:
            archive, _, record = linked[name]
            units[name] = dict(archive=str(archive), calls=record["calls"])
            relevant.add(name)
        pending.extend(units[name]["calls"])
    output = work / "loops.json"
    compiler("loops", write(work / "loops-request", paths), output)
    for name, profiles in json.loads(output.read_bytes()).items():
        units[name]["profiles"] = profiles
        relevant.update(p["plan"]["instance"] for p in profiles)
    declarations = {m["signature"]["name"]: m["signature"]
                    for pkg in packages for m in images.header(pkg)["members"]}
    sources, origins = {}, {}
    for name in sorted(relevant):
        source = link["nodes"].get(name, {}).get("source")
        if source in declarations:
            decl = declarations[source]
            sources[name] = dict(name=decl["sourceName"], location=decl["location"])
            origins[name] = decl["origin"]
    for name, unit in units.items():
        if "archive" in unit:
            continue
        caller = origins.get(unit["root"])
        contacts = set(link["units"][name]["uses"]["boundaries"])
        blocked = {}
        for callee in unit["calls"]:
            if callee not in contacts or callee not in origins:
                continue
            origin = origins[callee]
            path = origin.removeprefix(identity + "/")
            if callee in separate:
                source = sources[callee]["name"] or link["nodes"][callee]["source"]
                blocked[callee] = path + "#" + source
            elif caller != origin and origin in separate:
                blocked[callee] = path
        if blocked:
            unit["separateCalls"] = blocked
    return dict(units=units, sources=sources)


def boot_session():
    try:
        if sys.platform == "linux":
            return Path("/proc/sys/kernel/random/boot_id").read_text().strip()
        if sys.platform == "darwin":
            return subprocess.check_output(
                ["/usr/sbin/sysctl", "-n", "kern.bootsessionuuid"], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def native_toolchain(args, sdk_headers, wheel):
    cc = shutil.which(args.cc)
    if not cc:
        raise ValueError(f"C compiler {args.cc!r} was not found")
    base = ["-std=c11", "-fPIC", "-O3" if args.profile == "release" else "-O0"]
    flags = []
    if args.thinlto:
        flags.append("-flto=thin")
    if args.target:
        flags.append("--target=" + args.target)
    if sdk_headers:
        flags.extend(["-iquote", str(CORE)])
    flags.extend(args.cflag)
    native_flags = [*base, "-I", str(CORE / "runtime"), *flags]
    flag_key = base + flags if wheel else native_flags
    native_config = [cc, stamp(cc), flag_key, platform.system(), platform.machine(),
                     os.environ.get("MACOSX_DEPLOYMENT_TARGET"), os.environ.get("SDKROOT"),
                     wheel or file_stamps(sorted((CORE / "runtime").glob("*.h")))]
    # The same compiler and flags can target different CPUs on two hosts.
    if any(f.partition("+")[0] in ("-march=native", "-mcpu=native", "-mtune=native")
           for f in (*args.cflag, *args.ldflag)):
        native_config.append(boot_session() or os.urandom(16).hex())
    return cc, native_flags, native_config


def header_bindings(headers, unit, members):
    if not headers:
        return {}
    names = (members[n] for n in unit.get("members", [unit["symbol"]]))
    return {origin: headers[origin] for row in names
            for origin in row["foreign"] + row["inlineForeign"] if origin in headers}


def named_products(owners, names, units):
    if not owners:
        return []
    return sorted({origin for name in names for origin in units[name]["productSources"]
                   if origin.partition("/")[0] in owners})


def headers_changed(inputs):
    try:
        return any(stamp(path) != saved for path, saved in inputs.items())
    except FileNotFoundError:
        return True


def build(args, packages, store, work, compiler, compiler_id, wheel):
    root = packages[-1]
    stats = dict(checked=[], reused=[], admitted_packages=[], refreshed_packages=[], planned=[], optimized=[], objects=[], imported_bodies={},
                 linked=False, plan_rebuilt=False, plan_workers=0, packages=[p.identity for p in packages])
    if args.action == "inspect" and args.edits:
        if root.binary:
            raise ValueError("--edits needs a source package")
        # The reader admits the root and its overlay against the same dependency images.
        deps = packages[:-1]
        images, indices, *_ = admit(deps, compiler, compiler_id, store, work, stats, located=True, wheel=wheel)
        request = source_request(root, deps, images, indices, full=True)
        request["edits"] = str(args.edits.resolve())
        request["allowLocalRenaming"] = args.allow_local_renaming
        request["explain"] = args.explain
        dest = work / "decisions"
        compiler("inspect-edits", write(work / "edits-request", request), dest)
        return json.loads(dest.read_bytes()), None
    located = args.debug_info or args.action == "loops" or bool(args.emit_dir)
    images, indices, installed, body_versions, structure = admit(
        packages, compiler, compiler_id, store, work, stats, located=located, wheel=wheel)
    if args.action == "calls":
        entry = exported_member(root, images.header(root), args.entry) if args.entry and root.modules else args.entry
        return images.call_graph(packages, entry), None
    if args.action == "contract":
        header = images.header(root)
        query = dict(image=header, logical=header.get("logical", {}), entry=args.entry)
        dest = work / "contract"
        compiler("contract", write(work / "contract-request", query), dest)
        return json.loads(dest.read_bytes()), None
    stats["check_seconds"] = time.perf_counter() - args.started
    if args.action == "signature":
        header = images.header(root)
        query = dict(identity=root.identity, logical=header.get("logical", {}), entry=args.entry,
                     templates=header.get("templates", []))
        dest = work / "signatures.json"
        compiler("signature", write(work / "signature-request", query), dest)
        return json.loads(dest.read_bytes()), None
    if args.action == "interface":
        header = images.header(root)
        public = {m["signature"]["name"]: m for m in header["members"] if not m["signature"]["isPrivate"]}
        return {"package": root.identity, "contracts": public_contracts(indices[root.key], indices.values()),
                **({"modules":header["logical"]} if header.get("logical") else {}),
                **({"data": dict(symbols)} if (symbols := root.data_symbols) else {}),
                "requires_default_fp": sorted(n for n, m in public.items() if m["abi"]["fp"]),
                "optimization": {n: m["effects"] for n, m in public.items()}}, None
    stats["evaluated"] = []
    data = Regions(packages, images, body_versions, structure, store, work, compiler, compiler_id, stats)
    if data.versions:
        stats["data_seconds"] = time.perf_counter() - args.started - stats["check_seconds"]
    if args.action == "check":
        return stats, None
    if args.action in ("run","inspect"):
        if not args.entry:
            raise ValueError(f"package {args.action} requires --entry MODULE.MEMBER")
        name = exported_member(root, images.header(root), args.entry) if root.modules else args.entry
        needed = images.call_index(packages).reachable([name])
        query = dict(packages=images.link_inputs(packages, needed),root=name,inputs=args.inputs)
        if args.action == "run" and data.versions:
            refs = {r for p in packages for n, names in images.header(p).get("dataReads", {}).items()
                    if n in needed for r in names}
            query["byteFiles"] = data.files(sorted(refs))
        query["entryRanges"] = images.header(root).get("entryRanges",{}).get(name,[])
        dest = work / "observation.json"
        compiler(args.action, write(work / "inspection-request", query), dest)
        return json.loads(dest.read_bytes()), None
    root = expand_exports(root, images)
    entries = {args.program: "vive_program"} if args.program else root.exports
    workers = {key for key in root.local if "#" in key}
    local = set(root.local) - workers
    selected = {key for key in root.inline if "#" in key}
    inline = set(root.inline) - selected
    worker_roots, separate, inline_workers, inline_in, together = placement(
        root, images, set() if args.program or args.action == "pack" else workers, selected, packages)
    worker_roots.extend(archive_relocations(packages, images, installed))
    if args.profile != "release":
        inline_workers.clear()
        inline_in.clear()
    call_sites = set(root.call_sites)
    bound_calls = {symbol: [] for symbol in root.bound_calls}
    for option, symbols in (("inline", inline), ("local", local), ("call_sites", call_sites),
                            ("bound_calls", set(bound_calls)), ("reborrow", set(root.reborrow))):
        if unknown := symbols.difference(root.exports.values()):
            raise ValueError(f"{root.path}: unknown native.{option} export {min(unknown)}")
    bound_calls.update(root.reborrow)
    exports = [{"name": name, "symbol": symbol, "host": True, "entryRanges": [],
                "callSite": not args.program and symbol in call_sites,
                "boundCall": None if args.program else bound_calls.get(symbol),
                "headerInline": not args.program and symbol in inline,
                "localBodies": not args.program and symbol in local}
               for name, symbol in sorted(entries.items())]
    if root.modules:
        for export in exports:
            export["name"] = exported_member(root, images.header(root), export["name"])
            export["entryRanges"] = images.header(root).get("entryRanges",{}).get(export["name"],[])
    if args.action == "pack":
        exports = [{"name": m["signature"]["name"], "symbol": m["abi"]["symbol"], "host": False,
                    "entryRanges": [], "callSite": False, "boundCall": None, "headerInline": False, "localBodies": False}
                   for m in images.header(root)["members"]
                   if not m["signature"]["isPrivate"] and not m["signature"]["params"] and not m["signature"]["isMethod"]]
    resolve_reborrows(exports, (images.header(p) for p in packages))
    if not exports and not data.versions and args.action != "pack":
        raise ValueError(f"{root.path} needs [exports] mapping Core procedures to public C symbols")
    if len({e["symbol"] for e in exports}) != len(exports):
        raise ValueError("duplicate host export symbol")
    if overlap := data.versions.keys() & {e["symbol"] for e in exports}:
        raise ValueError(f"data and procedure share the symbol {min(overlap)!r}")
    table = root.signatures if not args.program and args.action in ("build", "emit") else None
    if table and (table in data.versions or table in root.exports.values()):
        raise ValueError(f"native.signatures needs a distinct symbol, got {table!r}")
    raw = root.c_abi if not args.program and args.action in ("build", "emit") else {}
    adapters = c_abi.entries(raw, entries.values(), {*data.versions, table})
    raw_declarations = c_abi.declarations(adapters)
    sources = {Path(name).name: [] for name in ("os", "sync", "owned_channel", "native/host_storage")
               if f"std@1/{name}.vive" in root.trusted}
    if args.program:
        name = exports[0]["name"]
        signature = indices[root.key].get("proc/" + name)
        if not signature:
            raise ValueError(f"unknown public program entry {args.program!r}")
        formals = signature[0]["args"]
        if (any(slot["live"] or slot["ty"] != "word" for slot in formals)
                or len(formals) > 1 or len(signature[0]["yes"]) != len(formals)):
            raise ValueError(f"{args.program}: a program takes no inputs and returns at most one word")
        sources["program"] = (["-DVV_STATUS"] if formals else []) + (["-DVV_OS"] if "os" in sources else [])
    runtime = CORE / "runtime"
    emit_only = args.action == "emit"
    sdk_headers = [path for pkg in packages if pkg.sdk and pkg.path != STDLIB
                   for path in pkg.path.parent.rglob("*.h")]
    # Debug locations and provider header searches can depend on the SDK path.
    portable = None if root.headers or sdk_headers or args.debug_info or any(f.startswith("-g") for f in args.cflag) else wheel
    cc, flags, native_config = (None, [], None) if emit_only or args.action == "loops" else native_toolchain(args, sdk_headers, portable)
    index = images.call_index(packages) if args.action == "pack" else None
    archive_workers = index.archive_workers() if index else []
    if root.reborrow and not installed and args.action != "pack" and args.profile == "release":
        index = exclusive_frames(exports, worker_roots, separate, images, packages)
    source_dirs = [[p.identity, str(p.path.parent)] for p in packages if not p.binary] if args.debug_info else []
    plan_base = [compiler_id, args.debug_info, source_dirs, [[k,structure[k]] for k in sorted(structure)], exports + worker_roots, root.trusted, args.profile, archive_workers, separate]
    output_key = encode([root.key, native_config, args.kind, args.program, args.ldflag, [str(p) for p in args.provider_object]])
    provider_stamps = file_stamps(args.provider_object)
    # Persist the exact reachable definitions from the preceding successful link.
    plan_key = encode([root.key, planning.Recipes.kind, args.action == "pack",
                       args.program, args.profile, args.debug_info])
    prior = store.json("plan-reads", plan_key, {})
    # Breakpoints, loop profiles and bounds remarks use physical sites.
    # Keep a separate receipt for reports that share the ordinary native plan.
    report_sites = located and not args.debug_info

    def reads(names, sites=args.debug_info):
        versions = {n: body_versions.get(n) for n in names}
        if sites:
            for n, v in versions.items():
                if v:
                    versions[n] = [*v, store.expected("body", encode([v[0], n]))]
        return versions
    observed = prior.get("sites" if report_sites else "versions")
    shared = prior.get("base") == plan_base and observed is not None
    current = reads(observed, args.debug_info or report_sites) if shared else {}
    valid_plan = shared and observed == current
    # Identical includes can resolve to different providers after a checkout moves.
    quote_dir = str(root.path.parent) if root.headers else None
    runtime_names = [*sources, "runtime"]
    runtime_inputs = runtime_names if portable else file_stamps(runtime / (name + ".c") for name in runtime_names)
    selection = [plan_base, prior.get("versions"), provider_stamps, runtime_inputs, root.headers, quote_dir]
    if data.versions:
        selection.append(data.versions.copy())
    if table:
        selection.append({"signatures": table})
    if raw:
        selection.append({"c_abi": raw})
    source_members = sorted({owner for pkg in packages for owner in pkg.source_members})
    if source_members:
        selection.append({"sourceMembers": source_members})
    if inline_workers or inline_in:
        selection.append({"inlineWorkers": sorted(inline_workers),
                          "inlineIn": {k: sorted(ns) for k, ns in inline_in.items()}})
    if args.program or args.action in ("pack", "loops") or args.profile != "release":
        together = []
    if together:
        selection.append({"together": together})
    last = store.json("selection", output_key)
    if args.action not in ("pack", "loops") and not args.emit_dir and valid_plan and last == selection:
        if not root.headers or not headers_changed(store.json("header-inputs", output_key, {})):
            stats["cache_hit"] = True
            return stats, output_key
    recipes = planning.Recipes(store, plan_key)
    recent = {}
    if valid_plan:
        link = store.json("link-plan", plan_key)
    else:
        started = time.perf_counter()
        index = index or images.call_index(packages)
        requests = 0
        def compile_plan(scope):
            nonlocal requests, recent
            roots = [e["name"] for e in exports]
            if scope:
                roots = scope["roots"] or roots
                scope["roots"] = roots
            needed = index.reachable(roots)
            entries = exports + [e for e in worker_roots if e["name"] in needed]
            req = dict(packages=images.link_inputs(packages, needed), exports=entries, selection=scope,
                       separate=list(separate), trusted=root.trusted, optimize=args.profile=="release", archiveWorkers=archive_workers,
                       debugInfo=args.debug_info, sourceDirs=source_dirs, executable=bool(args.program),
                       objectCalls=[(name, record["calls"]) for name, (_, _, record) in installed.items() if record["calls"]])
            dest = work / "plan.json"
            # Several refresh rounds can visit different compiler processes.
            requests += 1
            path = write(work / f"link-request-{requests}", req)
            compiler("plan", path, dest)
            result = planning.read(dest)
            recent = {u["symbol"]: i for i, u in enumerate(result["units"])}
            stats["plan_workers"] += len(result["nodes"])
            return result

        changed = None
        if shared:
            names = {n for n, v in observed.items() if v != current[n]}
            if names <= body_versions.keys():
                changed = names
        link = planning.update(recipes, compile_plan, changed, stats, inline, located=located)
        versions = reads(link["reads"])
        selection[1] = versions
        receipt = dict(base=plan_base, versions=versions)
        if report_sites:
            receipt["sites"] = reads(link["reads"], True)
        store.save("plan-reads", plan_key, encode(receipt))
        stats["plan_rebuilt"] = True
        stats["plan_seconds"] = time.perf_counter() - started
    plan, linked = planning.linked_plan(link, installed, pack=args.action == "pack")
    if args.action == "loops":
        if args.entry and args.entry not in entries:
            raise ValueError(f"{root.path}: unknown export {args.entry!r}")
        return loop_report(link, plan, recipes, entries.get(args.entry), packages, images, linked, store, work, compiler,
                           root.identity, separate), None
    if together:
        plan = planning.worker_groups(plan, together)
    protected = planning.fp_companions(link["units"], linked, args.action == "pack")
    cleanup = {n: obj for n, (_, _, obj) in linked.items()} | link["units"] if linked else link["units"]
    masked = planning.cleanup_masks(cleanup)
    layouts = planning.worker_frames(link["units"])
    row_owners, public_rows = planning.computed_rows(plan, link["units"])
    objects, tasks, object_keys = [], {}, []
    dependencies = {}
    dirty = set()
    signatures = {}
    unit_adapters = {}
    declares_raw = set()
    type_extents = {}
    owners = set(source_members)
    for i, unit in enumerate(plan):
        name = unit["symbol"]
        bindings = header_bindings(root.headers, unit, link["units"])
        members = unit.get("members", [name])
        protect = [n for n in members if n in protected]
        frames = sorted({item for n in members if n in layouts for item in layouts[n].items()})
        rows = sorted(row_owners.get(name, {}).items())
        # Inlining an existing definition cannot change placement. Only its
        # consumers need a new rendering, even in a multi-entry object.
        requested = local_definitions(members, link, inline_workers, inline_in)
        inputs = [name, native_config, GENERATED_INPUT, bindings, *protect]
        mask = [n for n in members if n in masked]
        if mask:
            inputs.append({"masked": mask})
        if bindings and raw_declarations:
            inputs.append(raw_declarations)
            declares_raw.add(i)
        wrappers = [a for n in members for a in adapters.get(n, ())]
        if wrappers:
            inputs.append({"c_abi": wrappers})
            unit_adapters[name] = wrappers
        named = named_products(owners, members, link["units"])
        if unit.get("together"):
            inputs.append({"together": members})
        if named:
            inputs.append({"sourceMembers": named})
        if requested:
            inputs.append(requested)
        if frames:
            inputs.append({"frames": frames})
        if rows:
            inputs.append({"rows": rows})
        key = encode(inputs)
        previous = store.json("recipe", key, {})
        if bindings and not emit_only:
            dependencies[i] = previous.get("headers", {})
            if previous.get("quote_dir") != quote_dir or headers_changed(dependencies[i]):
                dirty.add(i)
        obj = work / f"unit{i}.o"
        objects.append(obj)
        stats["imported_bodies"][name] = unit["imports"]
        generation = previous.get("generation", 0)
        object_keys.append([key, generation])
        same_compiler = previous.get("compiler") == compiler_id
        if i not in dirty and same_compiler and recipes.rendered(unit, previous["input"]):
            if "type_extents" in previous:
                type_extents[key] = previous["type_extents"]
            if not (table and unit["host"]):
                continue
            if "signatures" in previous:
                signatures[key] = previous["signatures"]
                continue
        # The link supplies the same policy for an in-memory or saved recipe.
        path = obj.with_suffix(".input")
        recipes.write(path, members, grouped="members" in unit)
        job = dict(input=str(path), output=str(obj.with_suffix(".c")))
        if protect or mask or requested or frames or rows or named:
            job["policy"] = dict(protect=protect, masked=mask, inlineWorkers=requested, frames=frames, rows=rows,
                                 sourceMembers=named)
        if unit.get("together"):
            job["together"] = [recent[n] for n in members] if all(n in recent for n in members) else []
        if "members" not in unit and name in recent:
            job["position"] = recent[name]
        tasks[i] = job
    del recipes

    def compile_unit(i):
        key, _ = object_keys[i]
        obj = objects[i]
        c = obj.with_suffix(".c")
        code = c.read_text()
        wrappers = unit_adapters.get(plan[i]["symbol"], ())
        if i in declares_raw or wrappers:
            if i in declares_raw:
                code = raw_declarations + code
            if wrappers:
                code = c_abi.wrap(code, wrappers, dict(emitted[i]["signatures"]))
            c.write_text(code)
        changed = i in dirty or code != store.get("c", key)
        if changed and not emit_only:
            # The same worker can occur at different positions in two archives.
            # Its object must not record the temporary unit number as its source.
            depfile = obj.with_suffix(".d")
            includes = ["-iquote", quote_dir, "-MD", "-MF", depfile, "-MT", "unit"] if i in dependencies else []
            with c.open("rb") as source:
                execute([cc, *flags, *includes, "-c", *GENERATED_INPUT, "-o", obj], stdin=source)
            if includes:
                dependencies[i] = file_stamps(p.absolute() for p in read_dependencies(depfile))
        if plan[i]["host"]:
            store.save("entry-header", key, Path(str(c) + ".h").read_bytes())
        return i, code, Path(str(c) + ".remarks").read_text(), changed

    # Render the changed recipes in one Core process before launching Clang.
    if tasks:
        metadata = work / "emitted"
        started = time.perf_counter()
        request = dict(jobs=list(tasks.values()), headers=list(root.headers.items()), signatures=bool(table or adapters))
        if recent:
            request["previous"] = str(work / f"link-request-{requests}")
        compiler("emit-many", write(work / "emit-request", request), metadata)
        stats["render_seconds"] = time.perf_counter() - started
        emitted = dict(zip(tasks, json.loads(metadata.read_bytes()), strict=True))
    with ThreadPoolExecutor() as pool:
        for i, code, remarks, changed in pool.map(compile_unit, tasks):
            key, _ = object_keys[i]
            reference = [plan_key, plan[i]["revision"]]
            name = plan[i]["symbol"]
            object_keys[i][1] += int(changed)
            saved = dict(input=reference, compiler=compiler_id, generation=object_keys[i][1])
            details = emitted[i]
            if table and plan[i]["host"]:
                saved["signatures"] = dict(details["signatures"])
                signatures[key] = saved["signatures"]
            type_extents[key] = details["typeExtents"]
            if type_extents[key]:
                saved["type_extents"] = type_extents[key]
            if i in dependencies:
                saved["headers"] = dependencies[i]
                saved["quote_dir"] = quote_dir
            if details["inlineOffsets"]:
                saved["inline_offsets"] = details["inlineOffsets"]
            store.save("recipe", key, encode(saved))
            store.save("remarks", key, remarks)
            stats["optimized"].append(name)
            if changed:
                store.save("c", key, code)
                if not emit_only:
                    store.save("object", key, objects[i].read_bytes())
                    stats["objects"].append(name)
    if args.emit_dir:
        args.emit_dir.mkdir(parents=True, exist_ok=True)
        for i, ((key, _), recipe) in enumerate(zip(object_keys, plan)):
            (args.emit_dir / f"{i}.c").write_text(store.get("c", key))
        write(args.emit_dir / "units.json", [r["symbol"] for r in plan])
        write(args.emit_dir / "bounds.json", [row for key, _ in object_keys for row in store.json("remarks", key)])
    target = dict(triple=args.target or f"{platform.machine()}-{platform.system().lower()}",
                  flags=args.cflag, deployment=os.environ.get("MACOSX_DEPLOYMENT_TARGET"))
    native_deps = {}
    for name, (path, built, record) in linked.items():
        if emit_only:
            raise ValueError(f"{path}: cannot emit C for prebuilt worker {name}")
        if built != target:
            raise ValueError(f"{path} provides {built} objects, requested {target}")
        native_deps[name] = (distribution.object_bytes(path, record), record["calls"], record["runtime"])
    if args.action == "pack":
        artifacts = dict(native_deps)
        for r, (key, _) in zip(plan, object_keys):
            # Store lenders must acquire the final link's disposer address.
            # Leave their declarations in the archive and re-emit the adapters.
            if not r["host"] and not r["states"]:
                artifacts[r["symbol"]] = (store.get("object", key), r["calls"], r["runtime"])
        images_to_pack = [images.unit(p) for p in packages]
        # A downstream compiler can evaluate a table across separately compiled helpers.
        bodies = index.reachable(index.tables).union(args.body)
        payload = distribution.assemble(root, images_to_pack, artifacts, bodies, not args.no_summaries, target, lock(packages), data, source_members, cleanup)
        return stats, payload
    for i, (name, (payload, _, _)) in enumerate(sorted(native_deps.items())):
        member = work / f"installed{i}.o"
        member.write_bytes(payload)
        objects.append(member)
        object_keys.append([name, file_stamps([installed[name][0]])])
    functions = cpp_functions(root.name, entries)
    entries = [(r["symbol"], key, type_extents.get(key, ()))
               for r, (key, _) in zip(plan, object_keys) if r["host"]]
    if table:
        data.signatures(table, signatures)
    codes = code_macros(m for pkg in packages for m in images.header(pkg)["headers"])

    def public_header():
        first = {}
        fragments = (share_types(first, store.get("entry-header", key), extents) for _, key, extents in entries)
        header = b"#pragma once\n" + data.header() + raw_declarations.encode() + b"\n".join([*fragments, *codes]) + cpp_types(first)
        return header + functions

    if any(r["runtime"] for r in plan) or any(row[2] for row in native_deps.values()):
        sources["runtime"] = []

    if emit_only:
        inputs = images.files | {str(p.path) for p in packages}
        inputs.update(str(p) for p in sdk_headers)
        for p in packages:
            if p.contract:
                inputs.add(str(p.path.parent / p.contract))
        if args.locked:
            inputs.add(str(root.path.with_name("vive.lock")))
        # Generic worker symbols can exceed the filename limit. Name each unit
        # by its linkage identity so edits and plan reorderings keep its path.
        declarations = {}
        for p in packages:
            for member in images.header(p)["members"]:
                sig = member["signature"]
                declarations[sig["name"]] = (p.identity, sig["origin"], sig["sourceName"] or sig["name"])

        def origin_of(symbol):
            source = link["nodes"][link["units"][symbol]["root"]]["source"]
            package, origin, procedure = declarations[source]
            return {"package": package, "path": origin.removeprefix(package + "/"), "procedure": procedure}

        units, origins, unit_exports, order = {}, {}, {}, {}
        for name in data.versions:
            filename = unit_filename(name)
            units[filename] = GENERATED_UNIT + store.get("data-c", name).encode()
            order[filename] = (("", ""), name)
        for r, (key, _) in zip(plan, object_keys):
            filename = unit_filename(r["symbol"])
            units[filename] = GENERATED_UNIT + store.get("c", key).encode()
            source = link["nodes"][r["root"]]["source"]
            # Place forwarding wrappers near their workers without assigning
            # them the worker's source-specific compilation flags.
            order[filename] = (declarations.get(source, ("", ""))[:2], r["symbol"])
            if r["host"]:
                unit_exports[filename] = [name for name in r.get("members", [r["symbol"]])
                                          if link["units"][name]["host"]]
                unit_exports[filename].extend(w.name for w in unit_adapters.get(r["symbol"], ()))
            if source is not None and (not r["host"] or r["uses"]["bodies"]):
                origins[filename] = origin_of(r["symbol"])
        stats.update(sources=sorted(inputs), units=sorted(units, key=order.__getitem__), origins=origins,
                     unit_exports=unit_exports, runtime=[name + ".c" for name in sources])
        for path in sdk_headers:
            units["runtime/" + path.relative_to(CORE).as_posix()] = GENERATED_HEADER + path.read_bytes()
        if root.split_headers:
            return stats, {**units, **split_headers(entries, codes, store, origin_of, root.identity, data.header() + raw_declarations.encode(), functions)}
        return stats, {**units, "package.h": public_header()}

    header = public_header()
    for obj, key in data.objects(cc, flags, native_config, stats):
        objects.append(obj)
        object_keys.append(key)
    if args.program:
        (work / "program-entry.h").write_bytes(header)

    def compile_runtime(item):
        name, options = item
        source = runtime / (name + ".c")
        runtime_key = encode([native_config, name if portable else stamp(source), options, header.decode() if name == "program" else None])
        obj = work / (name + ".o")
        cached = store.get("runtime", runtime_key)
        if cached is None:
            execute([cc, *flags, "-pthread", "-I", work, *options, "-c", source, "-o", obj])
            store.save("runtime", runtime_key, obj.read_bytes())
        else:
            obj.write_bytes(cached)
        return obj, [name, runtime_key]

    with ThreadPoolExecutor() as pool:
        for obj, runtime_key in pool.map(compile_runtime, sources.items()):
            objects.append(obj)
            object_keys.append(runtime_key)
    inputs = [object_keys, args.kind, args.ldflag, file_stamps(args.provider_object)]
    if store.json("link-inputs", output_key) != inputs:
        for obj, (key, _) in zip(objects[:len(plan)], object_keys):
            if not obj.exists():
                obj.write_bytes(store.get("object", key))
        dest = work / "library"
        if args.kind == "static":
            execute(["ar", "rcs", dest, *objects, *args.provider_object])
        else:
            linker_flags = [x for x in flags if x.startswith(("-flto", "--target="))]
            linux = "linux" in args.target if args.target else platform.system() == "Linux"
            if linux and args.thinlto and shutil.which("ld.lld") and not any("-fuse-ld=" in f for f in args.ldflag):
                linker_flags.append("-fuse-ld=lld")
            if args.kind == "shared" and (not args.target or linux or apple_target(args.target)):
                public = [*raw, *data.versions, *data.owner_tables, *(e["symbol"] for e in exports)]
                public.extend("vv_link_" + e["symbol"] for e in exports
                              if e["headerInline"] and link["units"][e["symbol"]]["states"])
                public.extend(public_rows)
                public.extend("vv_site_" + e["symbol"] for e in exports if e["callSite"])
                public.extend(prefix + e["symbol"] for e in exports if e["boundCall"] is not None
                              for prefix in ("vv_bind_", "vv_run_"))
                symbols = work / "exports"
                if apple_target(args.target):
                    symbols.write_text("".join("_" + name + "\n" for name in public))
                    linker_flags.extend(["-Wl,-dead_strip", "-Xlinker", "-exported_symbols_list", "-Xlinker", str(symbols)])
                elif platform.system() == "Linux" or args.target:
                    symbols.write_text("{ global: " + " ".join(name + ";" for name in public) + " local: *; };\n")
                    linker_flags.append("-Wl,--version-script=" + str(symbols))
            if args.kind == "shared":
                linker_flags.append("-shared")
            execute([cc, *linker_flags, *objects, *args.provider_object, "-pthread", "-lm", *args.ldflag, "-o", dest])
            if args.debug_info and apple_target(args.target):
                dsym = work / "symbols.dSYM"
                execute(["dsymutil", dest, "-o", dsym])
                store.save("dwarf", output_key, (dsym / "Contents/Resources/DWARF" / dest.name).read_bytes())
                store.save("dsym-info", output_key, (dsym / "Contents/Info.plist").read_bytes())
        store.save("executable" if args.program else "library", output_key, dest.read_bytes())
        store.save("link-inputs", output_key, encode(inputs))
        stats["linked"] = True
    if header != store.get("public-header", output_key):
        store.save("public-header", output_key, header)
    if root.headers:
        store.save("header-inputs", output_key, encode({p: s for row in dependencies.values() for p, s in row.items()}))
    store.save("selection", output_key, encode(selection))
    return stats, output_key


def build_target(args, root, name, entry):
    destination = root.path.parent / ".vive-build"
    if entry:
        if not name or Path(name).name != name or name in (".", ".."):
            raise ValueError(f"invalid program name {name!r}")
        if args.action == "test":
            destination /= "tests"
        out = args.output or destination / name
        products = {"executable": out}
        kind = "executable"
    else:
        kind = args.kind or "shared"
        suffix = ".a" if kind == "static" else (".dylib" if apple_target(args.target) else ".so")
        out = args.output or destination / ("lib" + root.name + suffix)
        products = {"library": out}
        if args.header:
            if args.header.resolve() == out.resolve():
                raise ValueError("the C header and library need distinct output paths")
            products["public-header"] = args.header
    flags = args.ldflag
    if kind == "shared" and apple_target(args.target):
        flags = dylib_flags(out, flags)
    if kind != "static" and args.debug_info and apple_target(args.target):
        dsym = out.parent / (out.name + ".dSYM") / "Contents"
        products.update({"dsym-info": dsym / "Info.plist", "dwarf": dsym / "Resources/DWARF" / out.name})
    return argparse.Namespace(**{**vars(args), "action": "build", "kind": kind, "program": entry, "ldflag": flags}), products


def targets(args, root):
    if args.action not in ("build", "run", "test") or (args.action == "run" and args.entry):
        return [(args, {})]
    programs = root.tests if args.action == "test" else root.binaries
    selection = args.test or args.bin
    if selection:
        if selection not in programs:
            raise ValueError(f"{root.path}: unknown target {selection!r}")
        programs = {selection: programs[selection]}
    if args.action == "run" and len(programs) != 1:
        raise ValueError("select a [bin] program with --bin NAME, or use --entry for Reference")
    if args.action == "test" and not programs:
        raise ValueError(f"{root.path}: no [test] targets")
    jobs = []
    if args.action == "build" and not selection and (root.exports or root.data or args.kind or args.header or not programs):
        jobs.append(build_target(args, root, None, None))
    if args.kind is None and args.header is None:
        jobs.extend(build_target(args, root, name, entry) for name, entry in programs.items())
    if len(jobs) > 1 and (args.output or args.emit_dir):
        raise ValueError("select a single target with --bin, --test or --kind for an explicit output path")
    return jobs


def compile_project(args, packages, binary, compiler, outputs):
    waited = 0
    root = packages[-1].path
    name = None if args.cache_key is None else (packages[-1].identity, args.cache_key)
    source = args.reuse_from or args.seed_from
    seed = manifest_path(source) if source else None
    trial = args.reuse_from is not None
    seed_report = {}
    release = wheel_identity(binary)
    while True:
        start = time.perf_counter()
        store = Store(args.cache, root, release or binary, seed=seed, trial=trial, name=name)
        try:
            if source and not seed_report:
                seed_report = dict(seed_status=store.seed_status, seed_seconds=time.perf_counter() - start)
            invoke = store.emitter(compiler) if args.action == "emit" and not trial else compiler
            with tempfile.TemporaryDirectory(prefix="vive-package-") as tmp:
                wheel = installed_wheel(store, binary, release)
                identity = wheel or [str(binary), stamp(binary)]
                result, product = build(args, packages, store, Path(tmp), invoke, identity, wheel)
            if not trial:
                expected = {kind: store.expected(kind, product) for kind in outputs}
                store.commit()
            if outputs:
                sizes = (store.publish_trial(product, outputs) if trial
                         else store.publish_products(product, expected, outputs))
                primary = "executable" if args.program else "library"
                result.update(output=str(outputs[primary]), binary_bytes=sizes[primary])
                if args.header:
                    result["header"] = str(args.header)
            break
        except CacheRace:
            waited += store.waited or 0
            continue
        finally:
            store.close()
    if args.action in ("emit", "build"):
        result.update(seed_report)
        if not trial:
            result["cache_entry"] = store.cache_entry
    if args.action == "emit":
        result["wait_seconds"] = waited
        result["check_seconds"] -= waited
        # Remove compiler-owned files that left the emitted package.
        for path in [*args.output.glob("unit_*.c"), args.output / "package-decls.h", *(args.output / "inline").rglob("*.h"),
                     *(args.output / "runtime/packages").rglob("*.h")]:
            if path.relative_to(args.output).as_posix() not in product and path.is_file():
                with path.open("rb") as f:
                    marker = GENERATED_UNIT if path.suffix == ".c" else GENERATED_HEADER
                    generated = f.read(len(marker)) == marker
                if generated:
                    path.unlink()
        for name, data in product.items():
            publish_if_changed(args.output / name, data)
    if args.action == "pack":
        root = packages[-1]
        out = args.output or root.path.parent / ".vive-build" / (root.name + ".vpkg")
        publish(out, product)
        result.update(output=str(out), binary_bytes=len(product))
    if args.action not in ("interface", "contract", "signature", "calls", "run", "inspect", "loops"):
        result["seconds"] = time.perf_counter() - args.started
    return result


def main(args=None):
    p = argparse.ArgumentParser(prog="vive package")
    p.add_argument("action", choices=("build", "emit", "check", "interface", "contract", "signature", "calls", "lock", "pack", "run", "test", "deps", "inspect", "loops"))
    p.add_argument("manifest", type=Path, nargs="?", default=Path("."))
    p.add_argument("--cache", type=Path, default=Path(os.getenv("XDG_CACHE_HOME", Path.home()/".cache"))/"vive"/"packages")
    p.add_argument("--cache-key", help="share a writable package cache across checkouts")
    prior = p.add_mutually_exclusive_group()
    prior.add_argument("--reuse-from", type=Path, help="build or emit using a read-only cache snapshot")
    prior.add_argument("--seed-from", type=Path, help="initialize an empty build or emit cache from another checkout")
    p.add_argument("--feature", action="append", default=[])
    target = p.add_mutually_exclusive_group()
    target.add_argument("--entry", help="select a member for Reference execution or inspection")
    p.add_argument("--allow-local-renaming", action="store_true",
                   help="compare private local slots by position when inspecting --edits")
    p.add_argument("--explain", action="store_true", help="explain unsuccessful trials by index with --edits")
    target.add_argument("--edits", type=Path, help="inspect proposed source replacements in a JSON file")
    target.add_argument("--bin", help="select a native program by name")
    target.add_argument("--test", help="select one native test by name")
    p.add_argument("--inputs", nargs="*", default=[])
    p.add_argument("--locked", action="store_true")
    p.add_argument("--profile", choices=("dev", "release"), default="release")
    p.add_argument("--target")
    p.add_argument("--thinlto", action="store_true")
    p.add_argument("--kind", choices=("static", "shared"), help="build only the selected library")
    p.add_argument("--debug-info", action="store_true", help="include source locations and named workers")
    p.add_argument("--debug", action="store_true", help="use --profile dev with --debug-info")
    p.add_argument("--sanitize", action="append", default=[], metavar="NAMES",
                   help="pass -fsanitize=NAMES to the compiler and linker and include debug info")
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--cflag", action="append", default=[])
    p.add_argument("--ldflag", action="append", default=[])
    p.add_argument("--provider-object", type=Path, action="append", default=[])
    p.add_argument("--emit-dir", type=Path)
    p.add_argument("--header", type=Path, help="write the library's public C declarations to this file")
    p.add_argument("--body", action="append", default=[], help="also publish this checked procedure body, or *")
    p.add_argument("--no-summaries", action="store_true", help="publish only mandatory admission facts and required bodies")
    p.add_argument("-o", "--output", type=Path)
    argv = list(sys.argv[1:] if args is None else args)
    separator = argv.index("--") if "--" in argv else len(argv)
    ns = p.parse_args(argv[:separator])
    if ns.cache_key is not None and ns.reuse_from:
        p.error("--cache-key selects a writable cache and cannot be combined with --reuse-from")
    if (ns.reuse_from or ns.seed_from) and ns.action not in ("emit", "build"):
        p.error("--reuse-from and --seed-from require package build or emit")
    program_args = argv[separator+1:]
    if program_args and (ns.action not in ("run", "test") or ns.entry):
        p.error("arguments after -- require a native run or test")
    if ns.allow_local_renaming and not ns.edits:
        p.error("--allow-local-renaming requires --edits")
    if ns.explain and not ns.edits:
        p.error("--explain requires --edits")
    if ns.edits and ns.action != "inspect":
        p.error("--edits requires package inspect")
    if ns.test and ns.action != "test":
        p.error("--test requires package test")
    if ns.bin and ns.action not in ("build", "run"):
        p.error("--bin requires package build or run")
    if (ns.kind or ns.header) and (ns.bin or ns.action in ("run", "test")):
        p.error("--kind and --header select library targets")
    if ns.action == "emit" and not ns.output:
        p.error("package emit requires -o DIRECTORY")
    ns.program = None
    if ns.debug:
        ns.profile = "dev"
    ns.debug_info = ns.debug_info or ns.debug or bool(ns.sanitize)
    if ns.debug_info:
        ns.cflag += ["-g", "-fno-omit-frame-pointer", "-fno-optimize-sibling-calls"]
    if ns.sanitize:
        flags = ["-fsanitize=" + ",".join(ns.sanitize), "-fno-sanitize-recover=all"]
        ns.cflag += flags
        ns.ldflag += flags
    if ns.header and ns.action != "build":
        p.error("--header requires package build")
    ns.started = time.perf_counter()
    try:
        packages = resolve(ns.manifest, ns.feature)
        root = packages[-1]
        if ns.action == "contract":
            root.contract = None  # Inspect changes before revising the root's promises.
        lockfile = root.path.with_name("vive.lock")
        if ns.action == "lock":
            publish(lockfile, (json.dumps(lock(packages), indent=2)+"\n").encode())
            print(lockfile)
            return 0
        if ns.locked and json.loads(lockfile.read_text()) != lock(packages):
            raise ValueError(f"{lockfile} disagrees with the selected package graph")
        if ns.action == "deps":
            print(json.dumps(lock(packages), indent=2))
            return 0
        binary = Path(os.environ.get("VIVE_PACKAGE_CORE", CORE / ".lake/build/bin/packageCore")).resolve()
        if not binary.is_file():
            raise ValueError(f"build the Core package compiler with 'cd {CORE} && lake build packageCore'")
        jobs = targets(ns, root)
        with package_compiler(binary) as compiler:
            results = [compile_project(job, packages, binary, compiler, outputs) for job, outputs in jobs]
        if ns.action == "run" and not ns.entry:
            program = Path(results[0]["output"]).absolute()
            os.execv(program, [str(program), *program_args])
        if ns.action == "test":
            failures = 0
            for result in results:
                program = Path(result["output"]).absolute()
                code = subprocess.call([program, *program_args])
                print(f"{program.name}: exit {code}", file=sys.stderr)
                failures += code != 0
            return int(failures != 0)
        print(json.dumps(results[0] if len(results) == 1 else {"targets": results}, indent=2))
        return 0
    except (ValueError, KeyError, OSError, sqlite3.Error) as e:
        print(f"vive package: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
