"""Run an ordinary Rust caller against the owning Vive provider on this target."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from check_words import CORE, HERE, run
from core.bench.host_oracle import worker_symbol


def qualify(issuer, out):
    out.mkdir()
    native = out / "native"
    cc, rust = os.environ["CC"], os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([issuer / ".lake/build/bin/nativeOwn", HERE / "host.vive", HERE / "host.api", "/dev/null", native])
    run([cc, "-std=c11", "-O2", "-I", issuer / "runtime", native / "geometry.c", "-o", out / "geometry"])
    geometry = native / "geometry.txt"
    geometry.write_text(run([out / "geometry"]))
    api = out / "api.rs"
    run(["python3", CORE / "tools/host_owned/render_rust.py", "--thread-neutral-provider",
         native / "manifest.json", geometry, api])
    results = {}
    for flavor, options in [
        ("release", ["-O3", "-march=x86-64-v3"]),
        ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]),
    ]:
        build = out / flavor
        build.mkdir()
        objects = []
        for source in sorted(native.glob("*.c")):
            if source.name == "geometry.c":
                continue
            obj = build / (source.stem + ".o")
            run([cc, "-std=c11", *options, "-I", issuer / "runtime", "-c", source, "-o", obj])
            objects.append(obj)
        run(["ar", "rcs", build / "libvive_host_owned.a", *objects])
        linker = ["-Clinker=" + cc]
        if flavor == "fatal":
            linker += ["-Cdefault-linker-libraries=yes", "-Clink-arg=-fsanitize=address,undefined", "-Clink-arg=-no-pie"]
        client = build / "client"
        subprocess.run([rust, "--edition=2024", "-O", *linker, HERE / "host_client.rs",
                        "-L", "native=" + str(build), "-l", "static=vive_host_owned", "-o", client],
                       check=True, env=dict(os.environ, VIVE_HOST_OWNED_API=str(api)))
        results[flavor] = run([client]).strip()
    assert results["release"] == results["fatal"]
    rejected = HERE/"cached-key-rejection.vive"
    diagnostics = {}
    for name, args in [("checker", ["vive","check",rejected]),
                       ("exporter", ["nativeC","export",rejected,"run","vive_resource_key"])]:
        result = subprocess.run([issuer/".lake/build/bin"/args[0], *args[1:]], text=True, capture_output=True)
        assert result.returncode == 1 and any(
            "Ticket" in line and "has no implicit disposer" in line for line in result.stderr.splitlines()
        ), result.stderr
        diagnostics[name] = result.stderr.strip()
        (out/(name+"-rejected.stderr")).write_text(result.stderr)
    summary = dict(source=run(["git", "-C", CORE, "rev-parse", "HEAD"]).strip(),
                   issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(), rust=version,
                   projection=worker_symbol(issuer,HERE/"host.vive","words_cached_child","tagged_key"),
                   geometry=geometry.read_text().splitlines(), results=results, mandatory_key_rejection=diagnostics)
    (out / "qualification.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--issuer", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    qualify(args.issuer, args.out)
