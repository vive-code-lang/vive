"""Reissue image codec providers and relink their original FFmpeg callers."""
import fcntl
import importlib
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from reservation_products.image_codecs import fetch, stock
from reservation_products.issued_sdk import link_client
from reservation_products.sdk import command, link_tool, registered_units


def sample(study, args, relative):
    samples = args.tools.get("samples", args.cache / "historical/sources/fate")
    url = study.manifest.get("sample_urls", {}).get(relative, "https://fate-suite.ffmpeg.org/" + relative)
    return fetch(samples / relative, url)


def tool(study, products, origin, role, name):
    path = study.output(products.cache) / origin / role / name
    return products.exe("-".join((origin, role, name)), path.relative_to(products.cache))


def library(study, args, source_role, role, local, *, source=None):
    source = source or study.source(args.sources, source_role)
    core = args.core or study.source(args.sources, "issuer") / "core"
    output = study.output(args.cache) / "providers" / role
    output.mkdir(parents=True, exist_ok=True)
    archive = output / ("libvive_" + study.id + ".a")
    with (output / "issue.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not archive.is_file():
            command([sys.executable, "-I", Path(__file__).resolve(), source, study.id,
                     output, core, args.native_c, args.cc, str(int(local))],
                    source / "core", output / "build.log")
    return source / "ports/ffmpeg" / study.id, archive


def build(study, args, roles, units, client, *, client_flags=(), inputs):
    output = study.output(args.cache)
    providers = {role: library(study, args, source_role, role, local)
                 for role, (source_role, local) in roles.items()}
    for origin in args.arm or ("git", "official"):
        started = perf_counter_ns()
        archive = args.archive if origin == "git" else args.tools.get("official-archive")
        upstream, sdk = stock(args.cache, origin, archive, args.cc, args.jobs,
                              args.tools.get(origin + "-sdk"))
        receipt = output / origin / "registered.json"
        records = json.loads(receipt.read_text())["roles"] if receipt.is_file() else {}
        for role in ("stock", *roles):
            if role in records:
                continue
            dest = output / origin / role
            dest.mkdir(parents=True, exist_ok=True)
            log = dest / "build.log"
            objects, libraries = [], []
            if role != "stock":
                port, provider = providers[role]
                flags = ["-DCONFIG_LIBVIVE_" + study.id.upper() + "=1", "-I" + str(provider.parent)]
                objects = registered_units(sdk, upstream, dest, units, [port / "ffmpeg.patch"], flags)
                libraries = [provider]
            for program in ("ffmpeg", "ffprobe"):
                link_tool(sdk, program, dest / program, objects, libraries, log, symbols=True)
            link_client(sdk, upstream, client, dest / "resident", args.cc,
                        [*objects, *libraries], flags=client_flags)
            records[role] = {
                "products": {name: (dest / name).stat().st_size for name in ("ffmpeg", "ffprobe", "resident")},
                "checked_provider_bytes": sum(path.stat().st_size for path in libraries),
                "components": {str(path.relative_to(dest)): {
                    "bytes": path.stat().st_size,
                    "checked_imports": sorted(line.split()[-1] for line in
                        subprocess.check_output(["nm", "-u", path], text=True).splitlines()
                        if line.split()[-1].startswith("vive_"))} for path in objects},
            }
        inputs(study, args, output / origin / "stock", output / "inputs")
        receipt.write_text(json.dumps({
            "ffmpeg_revision": study.manifest["ffmpeg_revision"], "origin": origin,
            "issuer": study.manifest["sources"]["issuer"]["issuer"], "roles": records,
            "elapsed_ns": perf_counter_ns() - started}, indent=2) + "\n")


if __name__ == "__main__":
    source, port, output, core, native, cc, local = sys.argv[1:]
    sys.path.insert(0, str(Path(source) / "ports/ffmpeg"))
    builder = importlib.import_module(port + ".build")
    builder.library(Path(output), Path(core), Path(native), cc, local_exports=bool(int(local)))
