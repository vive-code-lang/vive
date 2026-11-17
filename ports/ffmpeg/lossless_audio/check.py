"""Call both actual lossless DSP callbacks and compare the complete output and updated taps."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0,str(PORT))
from upstream.packages.lossless_audiodsp import package
from upstream.registered_client import compile_recipe, registered_object, link_client, overlay
from upstream.native_probe import recipe


def run(stock, out, native):
    rel = Path(package.caller + ".c")
    source = overlay(stock,out,package)
    link = out / "link"
    lib = package.library(link,native,compile_recipe(stock,rel)[0],CORE / "runtime")
    obj = registered_object(stock,rel,source,out/"lossless_audiodsp.o",
                            "-DCONFIG_LIBVIVE_LOSSLESS_AUDIODSP=1","-I"+str(link))
    data = []
    for tag, objects, archives in (("stock",[],[]),("checked",[obj],[lib])):
        exe = link_client(stock,HERE/"probe.c",out/tag,objects,archives)
        data.append(subprocess.check_output([exe]))
    assert data[0] == data[1] and data[0]
    cmd = recipe(stock,"tests/checkasm/checkasm.o","tests/checkasm/checkasm")
    pos = next(i for i,s in enumerate(cmd) if s.startswith("-lav") or s.startswith("libav") and s.endswith(".a"))
    cmd[pos:pos] = [obj,lib]
    cmd[cmd.index("-o")+1] = out/"checkasm"
    subprocess.run(cmd,cwd=stock,check=True)
    for binary in (stock/"tests/checkasm/checkasm",out/"checkasm"):
        subprocess.run([binary,"--test=llauddsp"],check=True)
    print(f"1,600 paired registered dot products and coefficient updates, {len(data[0]):,} matching bytes")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock",required=True,type=Path)
    cli.add_argument("--out",required=True,type=Path)
    cli.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    a=cli.parse_args();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
    run(a.stock.resolve(),out,a.native.resolve())
