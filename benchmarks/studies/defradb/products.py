"""Locate the public 76e33a06 default release built by the pinned Artifacts workflow."""
import json
import platform
import os
import tempfile
import shutil
import subprocess
from pathlib import Path
from zipfile import ZipFile
from .common import PIN, check_cli, run

REPO="sourcenetwork/defradb.rs"
RUN=40167502542
ARTIFACTS={("Darwin","arm64"):(12588997938,"defra-aarch64-apple-darwin"),
           ("Linux","x86_64"):(12589038566,"defra-x86_64-unknown-linux-gnu")}

def original(out,args,elf=False):
    if args.original: return check_cli(args.original,"pinned Rust product")
    if not args.fetch_products: return check_cli(None,"pinned Rust product")
    host=("Linux","x86_64") if elf else (platform.system(),platform.machine())
    if host not in ARTIFACTS: raise SystemExit("Supply --original for this host architecture.")
    artifact,name=ARTIFACTS[host]
    folder=(args.product_cache or out/"products")/name
    folder.mkdir(parents=True,exist_ok=True)
    destination=folder/"defra"
    if destination.is_file(): return destination.resolve()
    metadata=json.loads(run("gh","api",f"repos/{REPO}/actions/runs/{RUN}"))
    if metadata["head_sha"]!=PIN or metadata["conclusion"]!="success":
        raise ValueError("unexpected source revision or status of the recorded product build")
    meta=json.loads(run("gh","api",f"repos/{REPO}/actions/artifacts/{artifact}"))
    if meta["name"]!=name or meta["workflow_run"]["id"]!=RUN or meta["expired"]:
        raise ValueError("expected saved default-release artifact is unavailable")
    with tempfile.TemporaryDirectory(dir=folder,prefix="download-") as scratch:
        archive=Path(scratch)/"product.zip"
        with archive.open("wb") as f:
            subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{artifact}/zip"],stdout=f,check=True)
        product=Path(scratch)/"defra"
        with ZipFile(archive) as z, z.open("defra") as src, product.open("wb") as target:
            shutil.copyfileobj(src,target)
        product.chmod(0o755)
        os.replace(product,destination)
    return destination.resolve()
