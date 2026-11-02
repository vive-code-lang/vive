"""Stage the Regolith crate and storage dependency graph selected by Rust DefraDB."""
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import tomllib
import urllib.request

from benchmarks.toolchain_sources import archive, issuer_lock

REGOLITH = "3c3607082c96c84c33a4afef0c7ceb981edfaf54"
DEFRA = "76e33a06a85d4e5108a59f2aac92070df70e51de"


def stage_stock(regolith_repo, defra_repo, destination):
    """Restore Regolith and seed its standalone Cargo resolution from Rust76."""
    destination = Path(destination)
    marker = destination / ".vive-regolith-source.json"
    with issuer_lock(destination):
        if marker.is_file():
            return destination
        destination.mkdir(parents=True, exist_ok=True)
        if regolith_repo:
            archive(regolith_repo, REGOLITH, [], destination)
        else:
            url = f"https://codeload.github.com/sourcenetwork/regolith/tar.gz/{REGOLITH}"
            with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
                folder = Path(temp)
                download = folder / "source.tar.gz"
                urllib.request.urlretrieve(url, download)
                with tarfile.open(download) as source:
                    if source.pax_headers.get("comment") != REGOLITH:
                        raise ValueError(f"expected the Regolith Git archive of {REGOLITH}")
                    source.extractall(folder / "unpacked", filter="data")
                checkout, = (folder / "unpacked").iterdir()
                for item in checkout.iterdir():
                    item.rename(destination / item.name)
        names = ("Cargo.toml", "Cargo.lock")
        if defra_repo:
            with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
                root = Path(temp)
                archive(defra_repo, DEFRA, list(names), root)
                files = {name: (root / name).read_bytes() for name in names}
        else:
            files = {}
            for name in names:
                url = f"https://raw.githubusercontent.com/sourcenetwork/defradb.rs/{DEFRA}/{name}"
                with urllib.request.urlopen(url) as response:
                    files[name] = response.read()
        patches = tomllib.loads(files["Cargo.toml"].decode())["patch"]["crates-io"]
        (destination / "Cargo.lock").write_bytes(files["Cargo.lock"])
        with (destination / "Cargo.toml").open("a") as manifest:
            manifest.write("\n[patch.crates-io]\n")
            for name in ("kovan", "kovan-map"):
                terms = ", ".join(f"{key} = {json.dumps(value)}" for key, value in patches[name].items())
                manifest.write(f"{name} = {{ {terms} }}\n")
        marker.write_text(json.dumps({"regolith": REGOLITH, "rust_defradb": DEFRA}) + "\n")
    return destination


def production_closure(metadata):
    """Return the selected versions and features of normal and build dependencies."""
    packages = {package["id"]: package for package in metadata["packages"]}
    nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
    root = next(key for key, package in packages.items()
                if package["name"] == "regolith" and package["source"] is None)
    pending, reached = [root], set()
    while pending:
        current = pending.pop()
        if current in reached:
            continue
        reached.add(current)
        pending.extend(dep["pkg"] for dep in nodes[current]["deps"]
                       if any(kind["kind"] != "dev" for kind in dep["dep_kinds"]))
    rows = [{**{key: packages[current][key] for key in ("name", "version", "source")},
             "features": sorted(nodes[current]["features"])} for current in reached]
    return sorted(rows, key=lambda row: (row["name"], row["version"], row["source"] or ""))


def verify_production(metadata):
    selected = production_closure(metadata)
    original = json.loads(Path(__file__).with_name("regolith-production.json").read_text())
    if selected != original:
        raise ValueError("Regolith normal/build package versions, sources or features differ from the original selection")
    return selected


def resolve_stock(source, cargo, env, *, offline=False):
    command = [cargo, "metadata", "--format-version", "1", "--filter-platform", "x86_64-unknown-linux-gnu"]
    if offline:
        command.append("--offline")
    metadata = json.loads(subprocess.check_output(command, cwd=source, env=env))
    return verify_production(metadata)
