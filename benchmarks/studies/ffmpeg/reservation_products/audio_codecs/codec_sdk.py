"""Build the original FFmpeg registrations against the shared full native SDK."""
from concurrent.futures import ThreadPoolExecutor
from copy import copy
import json
import os
from pathlib import Path
import shutil
import subprocess

from reservation_products.issued_sdk import export_source, link_client
from reservation_products.prepare import issuer_lock
from reservation_products.sdk import compile_unit, configured, link_tool


HERE = Path(__file__).resolve().parent


def stock(study, args, origin):
    record = json.loads((HERE/"stock-sdk.json").read_text())
    archive = args.archive if origin=="git" else args.tools.get("release-archive",args.cache/"ffmpeg-8.1.1.tar.xz")
    profile=study.manifest.get("sdk_profile")
    name="codec-sdk-"+profile if profile else "codec-sdk"
    target=args.cache/"historical/reservation-products"/name/origin
    flags=[*record["flags"],*(record["profiles"][profile] if profile else ())]
    return configured(target,archive,args.cc,flags,max(1,args.jobs//2))


def overlay(upstream, destination, patches):
    paths = {patch:[line.removeprefix("+++ b/") for line in patch.read_text().splitlines()
                    if line.startswith("+++ b/lib") and line.endswith((".c",".h",".inc"))] for patch in patches}
    for name in {path for modified in paths.values() for path in modified}:
        target=destination/name
        target.parent.mkdir(parents=True,exist_ok=True)
        if (upstream/name).exists():
            shutil.copy2(upstream/name,target)
        else:
            target.unlink(missing_ok=True)
    for patch,modified in paths.items():
        subprocess.run(["git","apply","--whitespace=nowarn",*("--include="+name for name in modified),patch],
                       cwd=destination,check=True,env={**os.environ,"GIT_CEILING_DIRECTORIES":str(destination.parent)})


def registration(study, args, origin, role, upstream, sdk, provider, *, source_role=None):
    out=study.output(args.cache)/origin/role
    out.mkdir(parents=True,exist_ok=True)
    objects=[]
    archives=[]
    spec=study.manifest["registration"]
    selection=spec if provider else spec.get("native_arms",{}).get(role,spec.get("native"))
    if selection:
        port=Path("ports/ffmpeg")/spec["port"]
        source_role=source_role or role
        source=study.source(args.sources,selection.get("source",source_role))/port
        local=out/"source"
        local.mkdir(exist_ok=True)
        patches=selection.get("patches_by_role",{}).get(source_role) or selection.get("patches") or [selection["patch"]]
        paths=[source/p if isinstance(p,str) else
               study.directory/p["study_file"] if "study_file" in p else
               study.source(args.sources,p["source"])/port/p["file"] for p in patches]
        overlay(upstream,local,paths)
        flags=[]
        if provider:
            select=out/"selected.h"
            macro=spec["define"]
            select.write_text(f'#include "config.h"\n#undef {macro}\n#define {macro} 1\n')
            flags=["-include",select,"-I"+str(provider),"-I"+str(provider/"include"),"-I"+str(source)]
        for unit in selection.get("units_by_role",{}).get(source_role,selection["units"]):
            obj=out/(unit.replace("/","-")+".o")
            compile_unit(sdk,upstream,local,unit,obj,flags,out/"build.log")
            objects.append(obj)
    if provider:
        archives=[provider/spec["archive"]]
        imports=set()
        for obj in objects:
            symbols=subprocess.check_output(["nm","-u",obj],text=True)
            imports.update(line.split()[-1] for line in symbols.splitlines() if line.split())
        missing=set(spec["required_imports"])-imports
        if missing:
            raise ValueError(f"{role} registration lacks {sorted(missing)}")
        (out/"provider-imports.json").write_text(json.dumps(sorted(x for x in imports if "vive_" in x))+"\n")
    link_tool(sdk,"ffmpeg",out/"ffmpeg",objects,archives,out/"build.log")
    for name, source in study.manifest["clients"].items():
        path=study.directory/source if not source.startswith("shared/") else HERE/source.removeprefix("shared/")
        link_flags=study.manifest.get("client_link_flags",{}).get(name,[])
        link_client(sdk,upstream,path,out/name,args.cc,[*objects,*archives,*link_flags],
                    flags=study.manifest.get("client_flags",{}).get(name,[]))


def build(study, args):
    spec=study.manifest["registration"]
    providers={role:None for role in ("native",*spec.get("native_arms",{}))}
    for role in study.manifest["providers"]:
        compiler=study.manifest.get("provider_compilers",{}).get(role)
        selected=args
        if compiler:
            selected=copy(args)
            target=study.source(args.sources,compiler)
            selected.native_c=args.tools.get(compiler+"-native-c",target/"core/.lake/build/bin/nativeC")
            with issuer_lock(target):
                if not selected.native_c.is_file():
                    subprocess.run([args.tools.get("lake","lake"),"build","nativeC"],cwd=target/"core",check=True)
        providers[role]=export_source(study,selected,role,study.source(args.sources,role),spec.get("module",spec["port"]))
    def prepare(origin):
        upstream,sdk=stock(study,args,origin)
        for role,provider in providers.items():
            registration(study,args,origin,role,upstream,sdk,provider)
    with ThreadPoolExecutor(max_workers=min(2,args.jobs)) as pool:
        list(pool.map(prepare,("official","git")))
    if "issuers" in args.arm:
        from reservation_products.audio_codecs import issuer_pair
        issuer_pair.build(study,args)
