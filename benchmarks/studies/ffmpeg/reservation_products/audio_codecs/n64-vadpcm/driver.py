"""Compare the actual N64 FFCodec to the author's recording and corrected native C."""
import os
import struct
import subprocess

from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked,original
from reservation_products.audio_codecs.packet_jobs import packet_job
from reservation_products.audio_codecs.packet_observe import unpack_retained


def chunks(path):
    data=path.read_bytes()
    result={}
    offset=12
    while offset<len(data):
        tag,n=struct.unpack_from(">4sI",data,offset)
        offset+=8
        result[tag]=data[offset:offset+n]
        offset+=n+(n&1)
    return result


def build(study,args):
    codec_sdk.build(study,args)
    root=study.output(args.cache)
    media=root/"media"
    records=study.manifest["recordings"]
    source=chunks(original(args.inputs,"aifc",media/"sfx1.vadpcm.aifc",records["aifc"]))
    original_pcm=chunks(original(args.inputs,"aiff",media/"sfx1.pcm.aiff",records["aiff"]))[b"SSND"][8:]
    book=source[b"APPL"][16:]
    (media/"codebook.bin").write_bytes(book)
    wire=source[b"SSND"][8:]
    pcm=b"".join(struct.pack("<h",sample) for sample, in struct.iter_unpack(">h",original_pcm))
    for name,packets in (("one",[wire[:9]]),("eight",[wire[:72]]),("128",[wire[:1152]]),
                         ("whole",[wire[:4095],wire[4095:]])):
        tape=b"".join(struct.pack(">I",len(data))+data for data in packets)
        raw=b"".join(packets)
        (media/(name+".tape")).write_bytes(tape)
        (media/(name+".raw")).write_bytes(raw)
        (media/(name+".pcm")).write_bytes(pcm[:len(raw)//9*32])
        old=media/(name+"-upstream.pcm")
        old.write_bytes(unpack_retained(subprocess.check_output([root/"official/native/counter","adpcm_n64","1","0","direct"],
                                  env={**os.environ,"N64_CODEBOOK":book.hex()},input=tape,stderr=subprocess.DEVNULL)))
        if name in study.manifest.get("upstream_pcm",{}):
            checked(old,study.manifest["upstream_pcm"][name])


def jobs(study,products,work):
    from reservation_products.audio_codecs import issuer_pair
    return issuer_pair.jobs(study,products,work,recorded_jobs)


def recorded_jobs(study,products,work):
    media=study.output(products.cache)/"media"
    book=media/"codebook.bin"
    result=[]
    for origin in ("official","git"):
        for size in ("one","eight","128","whole"):
            for group,roles in (("author",("corrected","before","cached","r39","r40")),("upstream",("native",))):
                gold=media/(size+("-upstream.pcm" if group=="upstream" else ".pcm"))
                for metric in ("instructions","resident"):
                    if metric=="resident" and size not in ("one","whole"):
                        continue
                    name=f"{origin}-{group}-{size}-{metric}"
                    if products.requested_jobs and name not in products.requested_jobs:
                        continue
                    programs={role:study.exe(products,origin+"-"+role).parent for role in roles}
                    count=2 if size=="whole" else 1
                    if metric=="resident":
                        repeats=128 if size=="one" else 4
                        commands={role:[p/"resident",size,str(repeats),media/(size+".raw"),book,gold] for role,p in programs.items()}
                        result.append(packet_job(name,work,commands,gold,metric,count*repeats,"packet"))
                    else:
                        commands={role:[p/"counter","adpcm_n64","1","0","direct"] for role,p in programs.items()}
                        regions={role:"adpcm_decode_frame" if role in ("native","corrected") else "vive_adpcm_decode_frame" for role in roles}
                        result.append(packet_job(name,work,commands,gold,metric,count,"packet",
                                                 stdin=media/(size+".tape"),regions=regions,book=book,held_frame=True))
    return result
