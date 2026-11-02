"""Issue the original owning API, build its Rust caller and link the two original placements."""
import fcntl
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "benchmarks/studies/core/footprints"))
from objects import git_files

INDIRECT = "0ed9ef172872a9700cef580c93eecb801a181196"
GENERIC = "4de338709f99a66349a5058183b6c020671382c4"
ADAPTIVE = "014ce9f988dede2410c51297ed06d8414bad6877"
RADIX = "df0556fda5ac178134c4005a3589a6f2e630a438"
SOURCES = {"adaptive": ADAPTIVE, "radix": RADIX, "generic": GENERIC, "indirect": INDIRECT, "dense": INDIRECT}
ISSUERS = {"old": INDIRECT, "public": "a2a2968bcceec2dce3909c45eb9e45d73ebc0c62",
           "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
           "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
HISTORICAL = {"adaptive": "public", "radix": "public", "generic": "public", "indirect": "old", "dense": "old"}
FLAGS = ["-O3", "-march=x86-64-v3"]
FIXTURE = "core/bench/slice-bound-sort"
LAYOUTS = ("clock-first", "clock-padded")


def command(argv, env=None):
    return subprocess.check_output(argv, env=env).decode().strip()


def sdk(args, issuer):
    given = getattr(args, issuer + "_core")
    root = given.resolve() if given else args.cache / "issuers" / issuer / "core"
    native = root / ".lake/build/bin/nativeOwn"
    if not native.is_file():
        files = ["core/Vive", "core/Vive.lean", "core/HostOwnMain.lean", "core/lean-toolchain", "core/lakefile.toml",
                 "core/lake-manifest.json", "core/std", "core/runtime", "core/tools/host_owned"]
        git_files(args.repo, ISSUERS[issuer], files, root.parent)
        subprocess.run([args.lake, "build", "nativeOwn"], cwd=root, check=True)
    return root


def source(args, treatment, issuer, folder):
    files = ["core/std", *(FIXTURE + "/" + f for f in ("host.vive", "host.api", "host_client.rs", "order_inputs.rs"))]
    revision = ISSUERS[issuer] if treatment == "current" else SOURCES[treatment]
    git_files(args.repo, revision, files, folder)
    if treatment == "dense":
        subprocess.run(["git", "apply", "--whitespace=nowarn", str(HERE / "dense-source.patch")], cwd=folder,
                       env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(folder.parent.resolve())), check=True)
    if issuer == "after":
        for p in folder.rglob("*.vive"):
            p.write_text(p.read_text().replace("import storage\n", ""))
    return folder / FIXTURE


def provider(args, issuer, treatment, output):
    core = sdk(args, issuer)
    fixture = source(args, treatment, issuer, output / "source")
    generated = output / "native"
    native = core / ".lake/build/bin/nativeOwn"
    env = dict(os.environ, VIVE_STDLIB=str(output / "source/core/std"))
    command([native, fixture / "host.vive", fixture / "host.api", "/dev/null", generated], env)
    geometry = output / "geometry"
    command([args.cc, "-O2", "-std=c11", "-I", core / "runtime", generated / "geometry.c", "-o", geometry])
    sizes = command([geometry]).splitlines()
    if sizes != ["Words 24 8", "@word 8 8", "@loan 8 8"]:
        raise ValueError(("Words ABI", issuer, treatment, sizes))
    geometry_txt = generated / "geometry.txt"
    geometry_txt.write_text("\n".join(sizes)+"\n")
    api = output / "api.rs"
    command([sys.executable, core / "tools/host_owned/render_rust.py", "--thread-neutral-provider",
             generated / "manifest.json", geometry_txt, api])
    files = sorted(generated.glob("*.c"))
    historical = issuer in ("old", "public")
    original = json.loads(gzip.decompress((HERE / "original-providers.json.gz").read_bytes())).get(treatment)
    exact = []
    if historical:
        exact = [p.name for p in files if original["units"].get(p.name) == p.read_text()]
        if set(exact) != set(original["units"]):
            raise ValueError((issuer, treatment, "different archived provider units", sorted(set(original["units"])-set(exact))))
    objects = []
    for p in files:
        if p.name != "geometry.c":
            obj = output / (p.stem + ".o")
            command([args.cc, "-std=c11", *FLAGS, "-I", core / "runtime", "-c", p, "-o", obj])
            objects.append(obj)
    archive = output / "libvive_host_owned.a"
    command(["ar", "rcs", archive, *objects])
    owned = dict(os.environ, VIVE_HOST_OWNED_API=str(api))
    client = output / "client"
    command([args.rustc, "--edition=2024", "-O", "-Clinker="+args.cc, fixture / "host_client.rs",
             "-L", "native="+str(output), "-l", "static=vive_host_owned", "-o", client], owned)
    accepted = command([client])
    if original and accepted != original["owning_client"]:
        raise ValueError((issuer,treatment,accepted,original["owning_client"]))
    refused = output / "refused"
    command([args.rustc, "--edition=2024", "-O", "-Clinker="+args.cc, HERE / "refused.rs",
             "-L", "native="+str(output), "-l", "static=vive_host_owned", "-o", refused], owned)
    return archive, owned, dict(issuer=ISSUERS[issuer], geometry=sizes, original_units=exact,
                                owning_client=accepted, refused_cuts=command([refused]))


def driver_source(args):
    dest = args.cache / "driver"
    if not (dest / FIXTURE / "cached_clock.cpp").is_file():
        git_files(args.repo, ADAPTIVE, [FIXTURE+"/"+f for f in
                  ("cached_clock.cpp", "cached_clock.rs", "clock_host.c", "order_inputs.rs")], dest)
    return dest / FIXTURE


def build(args, role):
    output = args.cache / "products" / role
    output.mkdir(parents=True, exist_ok=True)
    with (output / ".lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        ready = output / "product.json"
        if ready.is_file():
            return json.loads(ready.read_text())
        fixture = driver_source(args)
        driver = output / "driver.o"
        command([args.cc, "-std=c11", *FLAGS, "-c", fixture / "clock_host.c", "-o", driver])
        pad = output / "pad.o"
        assembly = output / "pad.S"
        assembly.write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        command([args.cc, "-c", assembly, "-o", pad])
        extra = []
        info = {}
        if role == "cpp":
            body = output / "cpp.o"
            linker = args.cxx
            command([linker, "-std=c++20", *FLAGS, "-c", fixture / "cached_clock.cpp", "-o", body])
        else:
            flags, env = [], None
            if role != "rust":
                issuer, treatment = role.split("/")
                archive, env, info = provider(args, issuer, treatment, output)
                flags = ["--cfg", "vive_clock"]
                extra.append(archive)
            linker = args.cc
            body = output / "body.a"
            command([args.rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "--crate-type=staticlib",
                     *flags, fixture / "cached_clock.rs", "-o", body], env)
            extra += ["-lm", "-ldl", "-pthread"]
        entries = {}
        for layout in LAYOUTS:
            exe = output / layout
            command([linker, *FLAGS, *([pad] if layout == "clock-padded" else []), driver, body, *extra, "-o", exe])
            symbol = next(line for line in command(["nm", "-n", exe]).splitlines() if line.endswith(" T vive_sort_case"))
            entries[layout] = {"executable":str(exe), "entry_offset":int(symbol.split()[0], 16)}
        data = dict(role=role, entries=entries, **info)
        ready.write_text(json.dumps(data,indent=2)+"\n")
        return data
