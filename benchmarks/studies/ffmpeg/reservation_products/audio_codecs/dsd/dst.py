"""Run the native DST packet-stride prerequisite beside the four checked direct DSD codecs."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import subprocess
import sys

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import original
from reservation_products.issued_sdk import link_client
from reservation_products.sdk import compile_unit,link_tool


def chunk(tag,payload):
    return tag+struct.pack(">Q",len(payload))+payload+(b"\0" if len(payload)&1 else b"")


def decode(program,path,format):
    return [program,"-nostdin","-xerror","-v","error","-threads","1","-i",path,"-map","0:a:0",
            "-c:a","pcm_"+format,"-f",format,"pipe:1"]


def build(study,args,media):
    root=study.output(args.cache)
    src=study.directory/"dst"
    def sdk(origin):
        upstream,base=codec_sdk.stock(study,args,origin)
        family=root/origin/"dst"
        local=family/"source"
        codec_sdk.overlay(upstream,local,[src/"native-packet.patch"])
        fix=family/"dstdec.o"
        compile_unit(base,upstream,local,"libavcodec/dstdec",fix,[],family/"build.log")
        complete=root/origin/"complete"
        spec=study.manifest["registration"]
        checked=[complete/(unit.replace("/","-")+".o") for unit in spec["units"]]
        checked.append(root/"providers/complete"/spec["archive"])
        for role,units in (("native",[]),("native-fixed",[fix]),("checked-dsd",[fix,*checked])):
            out=family/role
            out.mkdir(parents=True,exist_ok=True)
            link_client(base,upstream,src/"preload.c",out/"preload",args.cc,units)
            link_client(base,upstream,src/"owned.c",out/"owned",args.cc,units)
            link_tool(base,"ffmpeg",out/"ffmpeg",units,[],out/"build.log")
    with ThreadPoolExecutor(max_workers=min(2,args.jobs)) as pool:
        list(pool.map(sdk,("official","git")))
    records=study.manifest["dst_media"]
    original(args.inputs,"dst-compressed",media/"compressed.dff",records["compressed"])
    original(args.inputs,"dst-reference",media/"compressed.s16",records["reference"])
    raw=(media/"stereo.dsd").read_bytes()
    source=(media/"stereo.dff").read_bytes()
    start=source.index(raw[:1024])
    header=source[16:start-12]
    payload=raw[:9408]+raw[18816:28224]
    short=media/"skipped.dff"
    short.write_bytes(chunk(b"FRM8",b"DSD "+header+chunk(b"DSD ",payload)))
    stock=root/"official/native/ffmpeg"
    (media/"skipped.pcm").write_bytes(subprocess.check_output(decode(stock,short,"f32le")))
    header=header.replace(b"DSD \x0fnot compressed",b"DST \x0fnot compressed")
    body=chunk(b"FRTE",struct.pack(">IH",len(raw)//9408,75))
    body+=b"".join(chunk(b"DSTF",b"\0"+raw[i:i+9408]) for i in range(0,len(raw),9408))
    (media/"uncompressed-dst.dff").write_bytes(chunk(b"FRM8",b"DSD "+header+chunk(b"DST ",body)))


def jobs(study,products,work):
    root=study.output(products.cache)
    media=root/"media"
    result=[]
    for origin in ("official","git"):
        for mode in ("buffer-fill","held-short","held-skip","compressed","raw-film"):
            name=origin+"-dst-"+mode
            if products.requested_jobs and name not in products.requested_jobs:
                continue
            roles=("native","native-fixed","checked-dsd") if mode in ("buffer-fill","compressed") else ("native-fixed","checked-dsd")
            folders={r:root/origin/"dst"/r for r in roles}
            if mode in ("compressed","raw-film"):
                fmt="s16le" if mode=="compressed" else "f32le"
                file="compressed.dff" if mode=="compressed" else "uncompressed-dst.dff"
                gold=(media/("compressed.s16" if mode=="compressed" else "complete.pcm")).read_bytes()
                commands={r:decode(p/"ffmpeg",media/file,fmt) for r,p in folders.items()}
                def observe(path,gold=gold,compressed=mode=="compressed"):
                    data=path.read_bytes()
                    if compressed:
                        if len(data)!=len(gold) or any(abs(a[0]-b[0])>1 for a,b in zip(struct.iter_unpack("<h",data),struct.iter_unpack("<h",gold))):
                            raise ValueError("compressed DST exceeds the independent one-unit S16 tolerance")
                    elif data!=gold:
                        raise ValueError("full raw DST differs from canonical DSD")
                    return data
                result.append(Job(name,commands,observe,len(gold),"PCM byte"))
            else:
                def calls(action):
                    return {r:[sys.executable,"-I",study.directory/"dst/observe.py",action,mode,r,p,media,
                               work/(name+"-"+r)] for r,p in folders.items()}
                result.append(Job(name,calls("measure"),Path.read_bytes,1,"packet history",
                                  qualification=calls("qualify"),inner_timer=lambda p:json.loads(p.read_text())))
    return result
