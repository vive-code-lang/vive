from concurrent.futures import ThreadPoolExecutor
from copy import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked, original
from reservation_products.issued_sdk import export_source, link_client
from reservation_products.prepare import issuer_lock
from reservation_products.sdk import compile_unit
from .controls import control


def export(study,args,role):
    source=study.source(args.sources,role)
    settings=copy(args)
    if role.startswith("strict-"):
        root=study.source(args.sources,"strict-compiler")
        settings.native_c=args.tools.get("strict-native-c",root/"core/.lake/build/bin/nativeC")
        with issuer_lock(root):
            if not settings.native_c.is_file():
                subprocess.run([args.tools.get("lake","lake"),"build","nativeC"],cwd=root/"core",check=True)
    provider=export_source(study,settings,role,source,"flac",script=study.directory/"export.py")
    return source,provider,provider/"include"


def c_control(study,args,name,prior,change=None,level="-O3"):
    source,provider,headers=prior
    out=study.output(args.cache)/"providers"/name
    out.mkdir(parents=True,exist_ok=True)
    c=out/"flac_frame.c"
    original=(provider/"flac_frame.c").read_text()
    c.write_text(control(original,change) if change else original)
    obj=c.with_suffix(".o")
    subprocess.run([args.cc,"-std=c11",level,"-fPIC","-I",source/"core/runtime","-include",
                    headers/"flac_vive.h","-c",c,"-o",obj],check=True)
    archive=out/"libvive_flac.a"
    shutil.copy2(provider/"libvive_flac.a",archive)
    subprocess.run(["ar","rcs",archive,obj],check=True)
    return source,out,headers


def link(study,args,origin,providers):
    upstream,sdk=codec_sdk.stock(study,args,origin)
    root=study.output(args.cache)/origin
    link_client(sdk,upstream,study.directory/"decode.c",root/"upstream-native/decode",args.cc,flags=["-O3"])
    for role,(source,provider,headers) in providers.items():
        out=root/role
        out.mkdir(parents=True,exist_ok=True)
        port=source/"ports/ffmpeg"
        prerequisites=("wide-number.patch","native-output-bounds.patch","native-buffer-retry.patch","native-init-cleanup.patch")
        patches=[port/"flac_parser"/name for name in prerequisites if (port/"flac_parser"/name).exists()]
        patches.append(port/"upstream/flac.patch")
        local=out/"source"
        codec_sdk.overlay(upstream,local,patches)
        selected=out/"selected.h"
        selected.write_text('#include "config.h"\n#undef CONFIG_LIBVIVE_FLAC\n#define CONFIG_LIBVIVE_FLAC 1\n')
        unit=out/"flacdec.o"
        compile_unit(sdk,upstream,local,"libavcodec/flacdec",unit,["-include",selected,"-I"+str(headers)],out/"build.log")
        entry="vive_flac_frame_planes" if role.startswith("private-") else "vive_flac_frame"
        undefined=subprocess.check_output(["nm","-u",unit],text=True).split()
        if entry not in undefined:raise ValueError(f"{role}: missing registered import {entry}")
        units=[unit]
        if (local/"libavcodec/flacdsp.c").exists():
            dsp=out/"flacdsp.o"
            compile_unit(sdk,upstream,local,"libavcodec/flacdsp",dsp,[],out/"build.log")
            units.append(dsp)
        link_client(sdk,upstream,study.directory/"decode.c",out/"decode",args.cc,[*units,provider/"libvive_flac.a"],flags=["-O3"])
    if origin=="official":
        link_client(sdk,upstream,study.directory.parent/"packet_tape.c",root/"packet-tape",args.cc)


def little_endian_batch(data):
    result=bytearray()
    offset=0
    while offset<len(data):
        length=int.from_bytes(data[offset:offset+4],"big")
        result.extend(length.to_bytes(4,"little"))
        result.extend(data[offset+4:offset+4+length])
        offset+=4+length
    return result


def corpus(study,args):
    out=study.output(args.cache)
    media=out/"media"
    wav=original(args.inputs,"wav",media/"200828-005.wav",study.manifest["recording"])
    _,sdk=codec_sdk.stock(study,args,"official")
    ffmpeg=sdk/"ffmpeg"
    decoded={}
    for fmt in ("s16","s32"):
        decoded[fmt]=subprocess.check_output([ffmpeg,"-v","error","-nostdin","-i",wav,"-map","0:a:0","-ar","48000",
                                             "-ac","2","-c:a","pcm_"+fmt+"le","-f",fmt+"le","-"])
    for name,shape in study.manifest["inputs_by_shape"].items():
        d=media/name
        d.mkdir(exist_ok=True)
        fmt=shape["format"]
        pcm=decoded[fmt][:shape["pcm_bytes"]]
        (d/"pcm").write_bytes(pcm)
        checked(d/"pcm",shape["pcm_sha256"])
        stream=d/"stream.flac"
        subprocess.run([ffmpeg,"-v","error","-y","-f",fmt+"le","-ar","48000","-ac","2","-i","pipe:0",
                        "-c:a","flac","-compression_level",str(shape["level"]),"-frame_size",str(shape["block"]),stream],
                       input=pcm,check=True)
        raw=d/"packets"
        subprocess.run([out/"official/packet-tape",stream,raw],check=True)
        (d/"batch").write_bytes(little_endian_batch(raw.read_bytes()))
        (d/"streaminfo").write_bytes(stream.read_bytes()[8:42])
        checked(d/"batch",shape["batch_sha256"])
        checked(d/"streaminfo",shape["streaminfo_sha256"])


def build(study,args):
    roles=study.manifest["source_providers"]
    with ThreadPoolExecutor(max_workers=min(args.jobs,len(roles))) as pool:
        providers=dict(zip(roles,pool.map(lambda r:export(study,args,r),roles)))
    for name in ("extent","order-extent","snapshot"):
        providers["strict-"+name]=c_control(study,args,"strict-"+name,providers["strict-before"],name)
    for tag in study.manifest["groups"]["o2"]:
        kind=tag.removeprefix("o2-")
        source={"single":"strict-selected","ordinary":"strict-ordinary","direct":"strict-direct"}.get(kind,"strict-before")
        change=kind if kind in ("wrapped","extent","order","order-extent") else None
        providers[tag]=c_control(study,args,tag,providers[source],change,"-O2")
    root=study.output(args.cache)
    issuer=args.tools.get("strict-native-c",study.source(args.sources,"strict-compiler")/"core/.lake/build/bin/nativeC")
    (root/"export-inputs.json").write_text(json.dumps({"native_c":str(issuer),
        "sources":{r:str(study.source(args.sources,r)) for r in ("strict-before","strict-selected")}}))
    with ThreadPoolExecutor(max_workers=min(2,args.jobs)) as pool:
        list(pool.map(lambda origin:link(study,args,origin,providers),("official","git")))
    corpus(study,args)


def jobs(study,products,work):
    result=[]
    out=study.output(products.cache)
    for origin in ("official","git"):
        for group,roles in study.manifest["groups"].items():
            entry="vive_flac_frame_planes" if group=="private" else "vive_flac_frame"
            for name,shape in study.manifest["inputs_by_shape"].items():
                base=out/"media"/name
                fmt=shape["format"]
                pcm=lambda program:[program,"pcm",base/"batch",base/"streaminfo",fmt,"1"]
                programs={role:study.exe(products,origin+"-"+role) for role in roles}
                qualification={role:pcm(program) for role,program in programs.items()}
                def observed(path,digest=shape["pcm_sha256"]):
                    checked(path,digest)
                    return path.read_bytes()
                metrics=("instructions","resident") if group=="private" or (group=="strict" and name=="l0") else ("instructions",)
                for metric in metrics:
                    label=f"{origin}-{group}-{name}-{metric}"
                    if products.requested_jobs and label not in products.requested_jobs:continue
                    repeat=4 if metric=="resident" else 1
                    if metric=="resident":
                        commands={role:[program,"measure",base/"batch",base/"streaminfo",fmt,str(repeat)]
                                  for role,program in programs.items()}
                    else:
                        commands={role:[sys.executable,"-I",study.directory/"counter.py",program,entry,base/"batch",
                                  base/"streaminfo",fmt,shape["pcm_sha256"],work/(label+"-"+role+".cg")]
                                  for role,program in programs.items()}
                    def measured(path,count=shape["frames"]*repeat,samples=shape["samples"]*repeat,digest=shape["digest"]*repeat):
                        data=json.loads(path.read_text())
                        if "frames" in data and (data["frames"]!=count or data["samples"]!=samples or data["digest"]!=digest):
                            raise ValueError("incomplete resident FLAC playback")
                        return data
                    result.append(Job(label,commands,observed,shape["frames"]*repeat,"decoded frame",
                                      qualification=qualification,inner_timer=measured))
        name=origin+"-native-l0-fixed-worker"
        if not products.requested_jobs or name in products.requested_jobs:
            shape=study.manifest["inputs_by_shape"]["l0"]
            base=out/"media/l0"
            program=study.exe(products,origin+"-upstream-native")
            cmd=[sys.executable,"-I",study.directory/"counter.py",program,"flac_decode_frame",
                 base/"batch",base/"streaminfo","s16",shape["pcm_sha256"],work/(name+".cg")]
            qual=[program,"pcm",base/"batch",base/"streaminfo","s16","1"]
            result.append(Job(name,{"native":cmd},Path.read_bytes,shape["frames"],"decoded frame",
                              qualification={"native":qual},inner_timer=lambda p:json.loads(p.read_text())))
        name=origin+"-private-weighted-resident"
        if not products.requested_jobs or name in products.requested_jobs:
            def weighted(action):
                return {r:[sys.executable,"-I",study.directory/"weighted.py",action,study.exe(products,origin+"-"+r),
                           out/"media",study.directory/"study.json","4"] for r in study.manifest["groups"]["private"]}
            count=sum(s["frames"] for s in study.manifest["inputs_by_shape"].values())*4
            result.append(Job(name,weighted("measure"),Path.read_bytes,count,"decoded frame",
                              qualification=weighted("qualify"),inner_timer=lambda p:json.loads(p.read_text())))
    for name in ("strict-export-instructions","strict-object-footprint"):
        if products.requested_jobs and name not in products.requested_jobs:
            continue
        export=name=="strict-export-instructions"
        roles=("strict-before","strict-selected") if export else (*study.manifest["groups"]["strict"],*study.manifest["groups"]["o2"])
        def resource(action):
            return {r:[sys.executable,"-I",study.directory/"resources.py",action,out,r,work] for r in roles}
        base=out/"media/l0"
        qualification=resource("qualify") if export else {r:[study.exe(products,"official-"+r),"pcm",base/"batch",base/"streaminfo","s16","1"] for r in roles}
        result.append(Job(name,resource("export" if export else "footprint"),Path.read_bytes,1,"compiled object",
                          qualification=qualification,inner_timer=lambda p:json.loads(p.read_text())))
    return result
