"""Measure the historical FITS row, AVCodec and file/stdin consumers."""
import hashlib
import json
from pathlib import Path
import sys
from reservation_products.image_rows.fits_cards import write as write_cards
from model import Job

HERE=Path(__file__).resolve().parent


def json_result(path):
    return json.loads(path.read_text())


def region_clock(path):
    result=json_result(path)
    return {"operation_ns":result["ns"],**{k:v for k,v in result.items() if k!="ns"}}


def region_job(name, programs, args, units, work):
    outputs={arm:work/(name+"-"+arm+".raw") for arm in programs}
    commands={arm:[exe,*args(arm),"-"] for arm,exe in programs.items()}
    qualify={arm:[*cmd[:-1],outputs[arm]] for arm,cmd in commands.items()}
    return Job(name,commands,Path.read_bytes,units,"frame",inner_timer=region_clock,qualification=qualify,output_files=outputs)


def command_job(name, programs, path, medium, literal=False):
    operand=path if medium=="file" else "pipe:0"
    incoming="-" if medium=="file" else path
    head=["-nostdin","-v","error","-threads","1","-f","fits","-i",operand]
    tail=[*(["-pix_fmt","gray16le","-vf","scale"] if literal else []),"-threads","1","-c:v","rawvideo","-f","rawvideo","pipe:1"]
    def commands(mode):
        return {arm:[sys.executable,"-I",HERE/"command.py",mode,incoming,ffmpeg,*head,*tail] for arm,ffmpeg in programs.items()}
    return Job(name,commands("time"),Path.read_bytes,1,"frame",inner_timer=json_result,qualification=commands("qualify"))


def jobs(study,products,work):
    out=study.output(products.cache)
    path=products.inputs.get("x0cj") or Path(json.loads((out/"inputs.json").read_text())["x0cj"])
    data=path.read_bytes()
    shape=study.manifest["sample"]
    assert len(data)==shape["bytes"] and hashlib.sha256(data).hexdigest()==shape["sha256"]
    pixels=work/"signed16-be.pixels"
    pixels.write_bytes(data[shape["offset"]:shape["offset"]+2*shape["pixels"]])
    direct={arm:products.exe("row-"+arm,(out/"row"/arm).relative_to(products.cache)) for arm in ("scalar","r56","fixed","quad","candidate")}
    result=[]
    for origin in ("official","git"):
        ffmpeg={arm:study.exe(products,origin+"-"+arm) for arm in ("stock","r56","matched-c","candidate")}
        registered={arm:exe.with_name("registered") for arm,exe in ffmpeg.items()}
        main={arm:direct[arm] for arm in ("scalar","r56","candidate")}
        result.append(region_job(origin+"-signed16-row",main,
                      lambda arm:[pixels,"scalar" if arm=="scalar" else "vive",16,512,"nearest"],16,work))
        result.append(region_job(origin+"-signed16-registered",registered,
                      lambda arm:["decode",path,512,512,"gray16le",0,8],8,work))
        for medium in ("file","stdin"):
            result.append(command_job(origin+"-signed16-"+medium,ffmpeg,path,medium,True))
    result.append(region_job("row-variants",direct,lambda arm:[pixels,"scalar" if arm=="scalar" else "vive",16,512,"nearest"],16,work))
    qual={};outputs={};cmd={}
    for arm,binary in direct.items():
        outputs[arm]=work/("row-count-"+arm+".pixels")
        qual[arm]=[binary,pixels,"scalar" if arm=="scalar" else "vive",1,512,"nearest",outputs[arm]]
        cmd[arm]=[sys.executable,"-I",HERE/"count.py",binary,pixels,arm,work/("row-count-"+arm+".callgrind")]
    result.append(Job("row-instructions-and-branches",cmd,Path.read_bytes,524288,"marked pixel",
                      inner_timer=json_result,qualification=qual,output_files=outputs))
    cards=work/"r56-general"
    write_cards(cards)
    for origin in ("official","git"):
        programs={arm:study.exe(products,origin+"-"+arm) for arm in ("stock","r56")}
        registered={arm:exe.with_name("registered") for arm,exe in programs.items()}
        for width,height in ((31,17),(320,180)):
            for fmt in ("gray","gbrap16be","float"):
                card=cards/f"{width}-{fmt}.fits"
                decoding="gray16le" if fmt=="float" else fmt
                cases=[("decode",card,decoding,0)]
                if fmt!="float":
                    cases.extend(("encode",cards/f"{width}-{fmt}.raw",fmt,neg) for neg in (0,1))
                for op,input_path,pixel_format,neg in cases:
                    name=f"{origin}-r56-general-{width}-{fmt}-{op}-stride{neg}"
                    result.append(region_job(name,registered,
                        lambda arm,o=op,p=input_path,w=width,h=height,f=pixel_format,n=neg:[o,p,w,h,f,n,8],8,work))
                for medium in ("file","stdin"):
                    result.append(command_job(f"{origin}-r56-general-{width}-{fmt}-{medium}",programs,card,medium))
    return result
