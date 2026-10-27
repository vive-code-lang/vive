"""Run original H.264 FATE reports and compare real MOV samples through the registered filter."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

TARGETS = ("fate-h264-bsf-mp4toannexb", "fate-h264-bsf-mp4toannexb-2",
           "fate-h264-bsf-mp4toannexb-new-extradata", "fate-h264_mp4toannexb_ticket5927",
           "fate-h264_mp4toannexb_ticket5927_2")


def run(args, **kwargs):
    return subprocess.run(args,capture_output=True,timeout=120,**kwargs)


def paired_decode(commands, work):
    files = [tempfile.TemporaryFile(dir=work) for _ in commands]
    children = [subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=err) for cmd,err in zip(commands,files)]
    size = 0
    try:
        while True:
            data = [p.stdout.read(1<<20) for p in children]
            if not all(d == data[0] for d in data):
                first = next((i for i,x in enumerate(zip(*data)) if len(set(x))!=1),min(map(len,data)))
                diagnostics=[]
                for child,errors in zip(children,files):
                    errors.seek(0)
                    diagnostics.append((child.poll(),errors.read()[-2048:]))
                raise AssertionError(("decoded planes differed",size+first,list(map(len,data)),diagnostics,commands))
            if not data[0]:
                break
            size += len(data[0])
        statuses = [p.wait(timeout=120) for p in children]
        assert len(set(statuses))==1,(statuses,commands)
        return size, statuses[0]
    finally:
        for p in children:
            if p.poll() is None:
                p.kill()
            p.wait()
        for f in files:
            f.close()


def grade(base, candidates, official, work):
    products=[base/name for name in ("stock","vive")]
    results=[]
    for name in TARGETS:
        fate=[]
        for product in products:
            r=run(["make","-j4","SAMPLES="+str(official),name],cwd=product)
            log=r.stdout+r.stderr
            (work/(product.name+"-"+name+".log")).write_bytes(log)
            assert r.returncode==0,(product,name,log.decode()[-2500:])
            report=(product/"tests/data/fate"/(name.removeprefix("fate-")+".rep")).read_text()
            assert report.split(":",2)[1]=="0",report
            fate.append(report)
        assert fate[0]==fate[1],(name,fate)
    films=sorted({p.resolve() for directory in candidates for p in directory.iterdir()
                  if p.suffix.lower() in (".mov",".mp4")})
    for n,path in enumerate(films):
        probe=run([products[0]/"ffprobe","-v","error","-select_streams","v:0","-show_entries",
                   "stream=codec_name","-of","csv=p=0",path])
        if probe.stdout.splitlines()[:1]!=[b"h264"]:
            continue
        outputs=[]
        for piped in (False,True):
            args=["-v","error","-i","pipe:0" if piped else path,
                  "-map","0:v:0","-c:v","copy","-bsf:v","h264_mp4toannexb","-f","h264","pipe:1"]
            converted=[run([p/"ffmpeg",*args],input=path.read_bytes() if piped else None) for p in products]
            assert (converted[0].returncode,converted[0].stdout)==(converted[1].returncode,converted[1].stdout),(path,piped)
            outputs.append((converted[0].returncode,converted[0].stdout))
        code, annex = outputs[0]
        if code or not annex:
            results.append(dict(file=path.name,file_status=code,annex_bytes=len(annex),pipe_status=outputs[1][0],
                                pipe_bytes=len(outputs[1][1])))
            continue
        stream=work/f"{n}.h264"
        stream.write_bytes(annex)
        flags=["-threads","1","-v","error","-i",stream,"-map","0:v:0","-fps_mode","passthrough","-f","rawvideo","pipe:1"]
        size,status=paired_decode([[p/"ffmpeg",*flags] for p in products],work)
        probes=[run([p/"ffprobe","-v","error","-show_entries","packet=size,pos,flags",
                     "-show_packets","-of","json","-f","h264",stream]) for p in products]
        assert probes[0].stdout==probes[1].stdout and probes[0].returncode==probes[1].returncode,path
        packets=json.loads(probes[0].stdout).get("packets",[])
        stream.unlink()
        results.append(dict(file=path.name,file_status=code,annex_bytes=len(annex),packets=len(packets),
                            pipe_status=outputs[1][0],pipe_bytes=len(outputs[1][1]),pipe_matches_file=outputs[1][1]==annex,
                            decoded_bytes=size,decode_status=status))
    return dict(fate=list(TARGETS),media=results)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=Path,required=True)
    p.add_argument("--originals",type=Path,action="append",required=True)
    p.add_argument("--official",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    a=p.parse_args()
    work=a.work.resolve(); work.mkdir(parents=True,exist_ok=True)
    results=grade(a.build.resolve(),a.originals,a.official.resolve(),work)
    (work/"media.json").write_text(json.dumps(results,indent=2)+"\n")
    media=results["media"]
    print(len(results["fate"]),"original FATE targets,",len(media),"MOV files,",
          sum(x.get("decoded_bytes",0) for x in media),"paired decoded bytes")
