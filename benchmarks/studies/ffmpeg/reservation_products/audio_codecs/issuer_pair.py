"""Compare the same registered codec under the pre- and post-unification Core issuers."""
from concurrent.futures import ThreadPoolExecutor
from copy import copy
from dataclasses import replace
import json
from pathlib import Path
import re
import shlex
import shutil

from reservation_products.issued_sdk import export_source
from reservation_products.prepare import source_exporter


ISSUERS=("before-unification","after-unification","historical-o3")


def source_for_issuer(study, args, arm, original, core):
    out=study.output(args.cache)/"issuer-sources"/arm
    shutil.copytree(original,out,dirs_exist_ok=True,
                    ignore=lambda path,names:{"runtime"} if Path(path)==original/"core" else set())
    shutil.copytree(core/"runtime",out/"core/runtime",dirs_exist_ok=True)
    changes={}
    if arm=="after-unification":
        count=0
        for file in out.rglob("*.vive"):
            source=file.read_text()
            migrated,n=re.subn(r"^import storage\r?\n","",source,flags=re.MULTILINE)
            if n:
                file.write_text(migrated)
                count+=n
        changes["obsolete_storage_imports"]=count
    if study.id=="aptx":
        helper=out/"ports/ffmpeg/avutil/local_exports.py"
        hint="        if source in inline_private:\n            command.append('--inline-private')\n"
        source=helper.read_text()
        if hint not in source:
            raise ValueError("the recorded aptX exporter does not contain its private inline hint")
        helper.write_text(source.replace(hint,""))
        changes["unsupported_private_inline_hint"]=1
    return out,changes


def build(study, args):
    from reservation_products.audio_codecs.codec_sdk import registration,stock
    role=study.manifest["issuer_comparison"]["provider"]
    original=study.source(args.sources,role)
    spec=study.manifest["registration"]
    providers={}
    edits={}
    for arm in ISSUERS:
        selected=copy(args)
        source=original
        if arm=="historical-o3":
            wrapper=study.output(args.cache)/"provider-clang-o3"
            wrapper.write_text("#!/bin/sh\nexec "+shlex.quote(args.cc)+' "$@" -O3\n')
            wrapper.chmod(0o755)
            selected.cc=str(wrapper)
        else:
            selected.native_c=args.tools.get(arm+"-native-c") or source_exporter(study,args,arm)
            core=study.source(args.sources,arm)/"core"
            source,edits[arm]=source_for_issuer(study,args,arm,original,core)
        providers[arm]=export_source(study,selected,arm,source,spec.get("module",spec["port"]))
    def link(origin):
        upstream,sdk=stock(study,args,origin)
        for arm,provider in providers.items():
            registration(study,args,origin,arm,upstream,sdk,provider,source_role=role)
    with ThreadPoolExecutor(max_workers=min(2,args.jobs)) as pool:
        list(pool.map(link,("official","git")))
    (study.output(args.cache)/"issuer-comparison.json").write_text(json.dumps(edits,indent=2)+"\n")


def arm_command(command, old, new, arm):
    result=[]
    for index,value in enumerate(command):
        if index and command[index-1]=="--profile":
            p=Path(value)
            value=p.with_name(p.stem+"-"+arm+p.suffix)
        elif isinstance(value,(Path,str)) and Path(value).is_relative_to(old):
            value=new/Path(value).relative_to(old)
        result.append(value)
    return result


def comparison(study, products, job):
    spec=study.manifest["issuer_comparison"]
    provider=spec["provider"]
    reference=spec["reference"]
    origin=job.name.split("-",1)[0]
    root=study.output(products.cache)/origin
    def commands(original):
        result={reference:original[reference],provider:original[provider]}
        for arm in ISSUERS:
            result[arm]=arm_command(original[provider],root/provider,root/arm,arm)
        return result
    def files(original):
        if original is None:return None
        return {reference:original[reference],provider:original[provider],
                **{a:original[provider] for a in ISSUERS}}
    return replace(job,name=job.name+"-issuers",commands=commands(job.commands),
                   qualification=commands(job.qualification) if job.qualification else None,
                   stdin_files=files(job.stdin_files))


def jobs(study, products, work, recorded):
    wanted=products.requested_jobs
    pairs={name.removesuffix("-issuers") for name in wanted if name.endswith("-issuers")}
    if not pairs:
        return recorded(study,products,work)
    selected=copy(products)
    selected.requested_jobs=wanted|pairs
    result=[]
    for job in recorded(study,selected,work):
        if job.name in wanted:result.append(job)
        if job.name in pairs and study.manifest["issuer_comparison"]["provider"] in job.commands:
            result.append(comparison(study,products,job))
    return result
