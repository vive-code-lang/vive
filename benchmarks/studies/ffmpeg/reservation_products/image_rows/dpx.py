"""The two original DPX process clocks, including the matched row substitution."""
import random
import subprocess
from pathlib import Path
from model import Job


FORMATS=(("gbrp10le",10),("gbrp12be",12),("rgb48le",16),("rgb48le",12))


def raw_frame(work, fmt):
    target=work/(fmt+".raw")
    if target.exists():
        return target
    bits={"gbrp10le":10,"gbrp12be":12,"rgb48le":16}[fmt]
    data=bytearray(random.Random(143+bits).randbytes(1280*720*6))
    if fmt.startswith("gbrp"):
        high=0 if fmt.endswith("be") else 1
        mask=(1<<(bits-8))-1
        data[high::2]=data[high::2].translate(bytes(x&mask for x in range(256)))
    target.write_bytes(data)
    return target


def jobs(study,products,work):
    result=[]
    for origin in ("official","git"):
        programs={arm:study.exe(products,origin+"-"+name) for arm,name in
                  (("repaired-c","repaired"),("previous-rows","previous"),("checked","checked"))}
        for fmt,bits in FORMATS:
            stem=fmt+"-"+str(bits)
            history=["command"] if (fmt,bits)==("rgb48le",16) else ["command","rows"]
            names={f"{origin}-{which}-{stem}-{direction}-{route}" for which in history
                   for direction in ("encode","decode") for route in ("file","stdin")}
            if products.requested_jobs and names.isdisjoint(products.requested_jobs):
                continue
            src=raw_frame(work,fmt)
            packet=work/(origin+"-"+stem+".dpx")
            encode=["-f","rawvideo","-pix_fmt",fmt,"-s","1280x720","-i",src,"-threads:v","1",
                    "-flags:v","+bitexact","-c:v","dpx","-bits_per_raw_sample",str(bits),"-f","image2pipe"]
            subprocess.run([programs["repaired-c"],"-v","error","-threads","1","-y",*encode,packet],check=True)
            decode=["-f","image2pipe","-c:v","dpx","-i",packet,"-threads:v","1","-c:v","rawvideo","-f","rawvideo"]
            for which in history:
                arms=["repaired-c","checked"] if which=="command" else ["repaired-c","previous-rows","checked"]
                for direction,source,argv in (("encode",src,encode),("decode",packet,decode)):
                    for route in ("file","stdin"):
                        name=f"{origin}-{which}-{stem}-{direction}-{route}"
                        if products.requested_jobs and name not in products.requested_jobs:
                            continue
                        opts=list(argv)
                        if route=="stdin":
                            opts[opts.index("-i")+1]="pipe:0"
                        commands={arm:[programs[arm],"-v","error","-threads","1","-y",*opts,"/dev/null"] for arm in arms}
                        qualify={arm:[*cmd[:-1],"pipe:1"] for arm,cmd in commands.items()}
                        result.append(Job(name,commands,Path.read_bytes,1,"720p frame",qualification=qualify,
                                          discard_timed_stdout=True,stdin_files={arm:source for arm in arms} if route=="stdin" else None))
    return result
