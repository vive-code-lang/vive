"""Run the original G.726 AVCodec packet clocks with the ITU-T Appendix II vectors."""
from io import BytesIO
from pathlib import Path
import struct
import subprocess
import zipfile

from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked,original
from reservation_products.audio_codecs.packet_jobs import packet_job


def vector(archive,name):
    with zipfile.ZipFile(archive) as files:
        for entry in files.namelist():
            if entry.upper().endswith(name):
                return bytes.fromhex(files.read(entry).rstrip(b'\x1a\r\n').decode())[:-1]
        for entry in files.namelist():
            if entry.lower().endswith((".zip",".exe")):
                content=BytesIO(files.read(entry))
                if zipfile.is_zipfile(content):
                    try:
                        return vector(content,name)
                    except KeyError:
                        pass
    raise KeyError(name)


def linear(sample):
    u=sample^255
    magnitude=(((u&15)*8+132)<<((u>>4)&7))-132
    return -magnitude if u&128 else magnitude


def build(study,args):
    codec_sdk.build(study,args)
    root=study.output(args.cache)
    media=root/"media"
    data=original(args.inputs,"vectors",media/"g726-app2.zip",study.manifest["vectors"])
    codes=vector(data,"DISK1/RESET/32/RN32FM.I")
    pcm=b"".join(struct.pack("<h",linear(n)) for n in vector(data,"DISK1/INPUT/NRM.M"))
    for codec in ("g726","g726le"):
        coded=bytes((x<<4|y) if codec=="g726" else (y<<4|x) for x,y in zip(codes[::2],codes[1::2]))
        for length,count in (("packet",1),("sequence",8)):
            for direction,raw,size in (("encode",pcm,4096),("decode",coded,1024)):
                name=f"{length}-{codec}-{direction}"
                tape=media/(name+".tape")
                tape.write_bytes(b"".join(struct.pack(">I",size)+raw[i*size:(i+1)*size] for i in range(count)))
                gold=media/(name+".gold")
                gold.write_bytes(subprocess.check_output([root/"official/native/counter",direction,codec,"4",tape]))
                for path,key in ((tape,name+".tape"),(gold,name+".gold")):
                    if key in study.manifest.get("outputs",{}):
                        checked(path,study.manifest["outputs"][key])


def jobs(study,products,work):
    from reservation_products.audio_codecs import issuer_pair
    return issuer_pair.jobs(study,products,work,recorded_jobs)


def recorded_jobs(study,products,work):
    media=study.output(products.cache)/"media"
    result=[]
    for origin in ("official","git"):
        for codec in ("g726","g726le"):
            for length,count in (("packet",1),("sequence",8)):
                for direction in ("encode","decode"):
                    shape=f"{length}-{codec}-{direction}"
                    tape=media/(shape+".tape")
                    gold=media/(shape+".gold")
                    for metric in ("instructions","resident"):
                        name=f"{origin}-{shape}-{metric}"
                        if products.requested_jobs and name not in products.requested_jobs:
                            continue
                        repeats=4 if metric=="resident" else 1
                        args=[direction,codec,"4",tape] if metric=="instructions" else [direction,codec,count,repeats,tape,gold]
                        program="counter" if metric=="instructions" else "resident"
                        calls={role:[study.exe(products,origin+"-"+role).parent/program,*map(str,args)] for role in ("native","stock-compatible")}
                        result.append(packet_job(name,work,calls,gold,metric,count*repeats,"packet"))
    return result
