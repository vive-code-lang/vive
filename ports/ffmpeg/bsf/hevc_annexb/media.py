"""Grade original HEVC FATE, MOV packets, side data, raw streams and decoded planes."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link
from bsf.h264_annexb.media import paired_decode

TARGETS=("fate-hevc-bsf-mp4toannexb","fate-hevc-extradata-reload","fate-ffmpeg-bsf-input")


def run(cmd, data=None):
    return subprocess.run(cmd,input=data,capture_output=True,timeout=120)


def damaged_decode(commands, work):
    # A malformed slice may leave the decoder's concealed pixels variable even
    # across two runs of stock. Compare every plane up to the native error, then
    # measure the entire ordinary decode and retain its first difference.
    strict=[run([cmd[0],"-xerror","-err_detect","explode",*cmd[1:]]) for cmd in commands]
    assert strict[0].returncode==strict[1].returncode and strict[0].stdout==strict[1].stdout
    prefix=strict[0].stdout
    first=None
    size=0
    with tempfile.TemporaryFile(dir=work) as errors:
        children=[subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=errors) for cmd in commands]
        try:
            while True:
                left,right=[p.stdout.read(1<<20) for p in children]
                assert len(left)==len(right)
                if not left:
                    break
                safe=prefix[size:size+len(left)]
                assert left.startswith(safe) and right.startswith(safe)
                if first is None and left!=right:
                    first=size+next(i for i,(a,b) in enumerate(zip(left,right)) if a!=b)
                size+=len(left)
            statuses=[p.wait(timeout=120) for p in children]
            assert statuses[0]==statuses[1] and size>=len(prefix)
        finally:
            for p in children:
                if p.poll() is None:
                    p.kill()
                p.wait()
    return len(prefix),statuses[0],dict(strict_status=strict[0].returncode,strict_bytes=len(prefix),
                                       default_bytes=size,default_equal_prefix=size if first is None else first)


def grade(base, work, samples, paths, san):
    programs=[base/n for n in ("stock","vive")]
    clients=[]
    for p in programs:
        flags=client_link(p)
        exe=work/("stream-"+p.name);flags[flags.index("ffprobe_g")]=str(exe)
        subprocess.run([flags[0],*(["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if san else []),
                        "-I.","-Isrc",HERE/"stream.c",*flags[1:]],cwd=p,check=True)
        clients.append(exe)
    for target in TARGETS:
        reports=[]
        for p in programs:
            r=subprocess.run(
                ["make","-j3","SAMPLES="+str(samples),target],cwd=p,capture_output=True,timeout=120)
            (work/(p.name+"-"+target+".log")).write_bytes(r.stdout+r.stderr)
            assert r.returncode==0,(p,target,(r.stdout+r.stderr)[-1800:])
            report=(p/"tests/data/fate"/(target.removeprefix("fate-")+".rep")).read_text()
            assert report.split(":",2)[1]=="0",report
            reports.append(report)
        assert reports[0]==reports[1],target
    films=list(paths)+[programs[0]/"tests/data/hevc-mp4.mov"]
    rows=[]
    for n,path in enumerate(films):
        fields=run([programs[0]/"ffprobe","-v","error","-select_streams","v:0","-show_entries",
                    "stream=codec_name,nb_frames","-of","json",path])
        info=json.loads(fields.stdout).get("streams",[])
        if not info or info[0].get("codec_name")!="hevc":
            continue
        pair=[run([exe,path]) for exe in clients]
        assert (pair[0].returncode,pair[0].stdout,pair[0].stderr)==(pair[1].returncode,pair[1].stdout,pair[1].stderr),(path,pair[0].stderr[-250:],pair[1].stderr[-250:])
        assert pair[0].returncode==0,(path,pair[0].stderr)
        events=[line.split("\t") for line in pair[0].stderr.decode().splitlines()]
        inputs=[r for r in events if r[0]=="I"];outputs=[r for r in events if r[0]=="P"];held=[r for r in events if r[0]=="H"]
        rejected={r[1]:int(r[2]) for r in events if r[0]=="R"}
        assert [r[1:2]+r[3:] for r in inputs if r[1] not in rejected]==[r[1:2]+r[3:] for r in outputs],(path,"packet properties")
        total=sum(int(r[2]) for r in outputs)
        extra_owners=[]
        pos=total
        for h in held:
            original=next(r for r in outputs if r[1]==h[1])
            assert h[1:]==original[1:]
            position=sum(int(r[2]) for r in outputs[:outputs.index(original)])
            length=int(h[2])
            assert pair[0].stdout[pos:pos+length]==pair[0].stdout[position:position+length]
            pos+=length
            if int(h[8]): extra_owners.append(int(h[8]))
        assert pos==len(pair[0].stdout)
        wire=pair[0].stdout[:total]
        movie_bytes=path.read_bytes()
        pipe_counts={}
        for pipe in (False,True):
            args=["-v","error","-i","pipe:0" if pipe else path,"-map","0:v:0","-c:v","copy",
                  "-bsf:v","hevc_mp4toannexb","-f","hevc","pipe:1"]
            results=[run([p/"ffmpeg",*args], movie_bytes if pipe else None) for p in programs]
            assert (results[0].returncode,results[0].stdout)==(results[1].returncode,results[1].stdout),path
            if not pipe:
                assert results[0].returncode==0 and results[0].stdout==wire,(path,len(wire),len(results[0].stdout))
            pipe_counts[str(pipe)]=[results[0].returncode,len(results[0].stdout)]
        raw=work/(str(n)+".hevc");raw.write_bytes(wire)
        decoder=lambda p,f:[p/"ffmpeg","-threads","1","-v","error","-i",f,"-map","0:v:0",
                              "-fps_mode","passthrough","-threads:v","1","-f","rawvideo","pipe:1"]
        commands=[decoder(p,raw) for p in programs]
        damage=None
        if rejected:
            decoded,status,damage=damaged_decode(commands,work)
        else:
            decoded,status=paired_decode(commands,work)
        frame_args=["-v","error","-select_streams","v:0","-show_frames","-show_entries",
                    "frame=width,height,pix_fmt,side_data_list","-of","json",raw]
        probe=[run([p/"ffprobe",*frame_args]) for p in programs]
        assert (probe[0].returncode,probe[0].stdout)==(probe[1].returncode,probe[1].stdout),path
        frame_count=len(json.loads(probe[0].stdout).get("frames",[]))
        row=dict(file=path.name,source_bytes=len(movie_bytes),packets=len(outputs),rejected=rejected,annex_bytes=total,commands=pipe_counts,
                 held_packets=len(held),held_bytes=pos-total,held_new_extradata=extra_owners,
                 input_new_extradata=[int(r[8]) for r in inputs if int(r[8])],
                 decoded_bytes=decoded,frames=frame_count,decode_status=status)
        if damage:
            row["damaged_decode"]=damage
        if path.name=="extradata-reload-multi-stsd.mov":
            assert int(info[0]["nb_frames"])==4 and len(inputs)==4 and len(row["input_new_extradata"])>=1
            assert extra_owners==row["input_new_extradata"][:1]
            native=[]
            for route,source in (("container",path),("elementary",raw)):
                results=[run([exe,"--decode",source]) for exe in clients]
                assert results[0].returncode==results[1].returncode==0
                assert (results[0].stdout,results[0].stderr)==(results[1].stdout,results[1].stderr)
                planes=[[int(x) for x in line.split()[1:]] for line in results[0].stderr.splitlines()]
                assert len(planes)==4 and sum(f[-1] for f in planes)==len(results[0].stdout)
                row[route+"_native_frames"]=planes
                row[route+"_native_bytes"]=len(results[0].stdout)
                native.append(results[0].stdout)
            row["original_equals_native_elementary_decode"]=native[0]==native[1]
            # FFmpeg's input BSF passes the packet side data directly to the decoder.
            input_filtered=[]
            for product in programs:
                cmd=decoder(product,path)
                at=cmd.index("-i")
                cmd[at:at]=["-bsf:v","hevc_mp4toannexb"]
                response=run(cmd)
                log=re.sub(rb" @ 0x[0-9a-fA-F]+",b" @ context",response.stderr)
                input_filtered.append((response.returncode,response.stdout,log))
            assert input_filtered[0]==input_filtered[1]
            rc,pixels,log=input_filtered[0]
            assert pixels and native[0].startswith(pixels)
            row["input_bsf_status"]=rc
            row["input_bsf_decoded_bytes"]=len(pixels)
            row["input_bsf_decoder_log"]=log.decode()
            (work/"four-frame-stream.tsv").write_bytes(pair[0].stderr)
        raw.unlink()
        rows.append(row)
    return dict(targets=TARGETS,media=rows)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--samples",type=Path,required=True)
    p.add_argument("--file",type=Path,action="append",required=True)
    p.add_argument("--sanitize",action="store_true")
    a=p.parse_args();w=a.work.resolve();w.mkdir(parents=True,exist_ok=True)
    r=grade(a.build.resolve(),w,a.samples.resolve(),[f.resolve() for f in a.file],a.sanitize)
    (w/"media.json").write_text(json.dumps(r,indent=2)+"\n")
    print(len(r["targets"]),"upstream targets;",len(r["media"]),"movies;",sum(x["decoded_bytes"] for x in r["media"]),"directly compared decoded bytes")
