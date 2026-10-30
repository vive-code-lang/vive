"""Run the VVC FATE references and compare all packets and native decoded planes of original MP4s."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link


def command(args, data=None):
    return subprocess.run(args,input=data,capture_output=True,timeout=360)


def streams(tools,source,work):
    logs=[tempfile.TemporaryFile(dir=work) for _ in tools]
    children=[subprocess.Popen([exe,"--decode",source],stdout=subprocess.PIPE,stderr=f) for exe,f in zip(tools,logs)]
    total=0
    try:
        while True:
            blocks=[p.stdout.read(1<<20) for p in children]
            assert blocks[0]==blocks[1],(source,"native decoded planes",total)
            if not blocks[0]:break
            total+=len(blocks[0])
        codes=[p.wait(timeout=360) for p in children]
        assert codes[0]==codes[1],(source,codes)
        for f in logs:f.seek(0)
        traces=[f.read() for f in logs];assert traces[0]==traces[1],source
        lines=[row.split() for row in traces[0].splitlines()]
        frames=[[int(x) for x in row[1:]] for row in lines if row[0]==b"F"]
        errors=[[row[1].decode(),int(row[2]),int(row[3])] for row in lines if row[0]==b"E"]
        assert total==sum(f[-1] for f in frames)
        return dict(status=codes[0],bytes=total,frames=frames,errors=errors)
    finally:
        for p in children:
            if p.poll() is None:p.kill()
            p.wait()
        for f in logs:f.close()


def direct(tools,source):
    pair=[command([p,source]) for p in tools]
    assert (pair[0].returncode,pair[0].stdout,pair[0].stderr)==(pair[1].returncode,pair[1].stdout,pair[1].stderr),source
    assert pair[0].returncode==0,(source,pair[0].stderr[-600:])
    events=[line.split("\t") for line in pair[0].stderr.decode().splitlines()]
    inputs=[r for r in events if r[0]=="I"];outputs=[r for r in events if r[0]=="P"];held=[r for r in events if r[0]=="H"]
    rejected={r[1]:int(r[2]) for r in events if r[0]=="R"}
    assert [r[1:2]+r[3:] for r in inputs if r[1] not in rejected]==[r[1:2]+r[3:] for r in outputs],(source,"properties")
    size=sum(int(r[2]) for r in outputs);pos=size
    for owner in held:
        index=next(i for i,r in enumerate(outputs) if r[1]==owner[1]);original=outputs[index]
        assert owner[1:]==original[1:]
        at=sum(int(r[2]) for r in outputs[:index]);n=int(owner[2]);assert pair[0].stdout[pos:pos+n]==pair[0].stdout[at:at+n]
        pos+=n
    assert pos==len(pair[0].stdout)
    return pair[0].stdout[:size],dict(inputs=len(inputs),packets=len(outputs),annex_bytes=size,rejected=rejected,
        init=events[0][1:],retained=len(held),retained_bytes=pos-size,side_counts=[(r[1],r[7],r[8]) for r in outputs if int(r[7])])


def grade(base,work,samples,san):
    programs=[base/n for n in ("stock","vive")];clients=[]
    for p in programs:
        flags=client_link(p);exe=work/("stream-"+p.name);flags[flags.index("ffprobe_g")]=str(exe)
        subprocess.run([flags[0],*(["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if san else []),
                        "-DANNEXB_TEST_VVC","-I.","-Isrc",HERE.parent/"hevc_annexb/stream.c",*flags[1:]],cwd=p,check=True)
        clients.append(exe)
    raw=sorted((samples/"vvc-conformance").glob("*.bit"));targets=["fate-vvc-conformance-"+f.stem for f in raw]
    reports=[]
    for p in programs:
        run=subprocess.run(["make","-k","-j4","SAMPLES="+str(samples),*targets],cwd=p,capture_output=True,timeout=600)
        (work/(p.name+"-fate.log")).write_bytes(run.stdout+run.stderr)
        assert run.returncode==0,(p,run.stderr[-400:])
        rs=[(p/"tests/data/fate"/(t.removeprefix("fate-")+".rep")).read_text() for t in targets]
        assert all(r.split(":",2)[1]=="0" for r in rs);reports.append(rs)
    assert reports[0]==reports[1]
    raw+=sorted((samples/"vvc").glob("*.266"));movies=sorted((samples/"mpeg").glob("*.mp4"))
    remux=work/"remux";remux.mkdir(exist_ok=True)
    for f in raw:
        mov=remux/(f.stem+".mp4")
        r=command([programs[0]/"ffmpeg","-v","error","-f","vvc","-i",f,"-map","0:v:0","-c:v","copy","-strict","experimental",
                   "-tag:v","vvc1","-movflags","+faststart","-y",mov]);assert r.returncode==0,(f,r.stderr)
        movies.append(mov)
    records=work/"movies";records.mkdir(exist_ok=True)
    def film(path):
        wire,row=direct(clients,path)
        row.update(file=path.name,source_bytes=path.stat().st_size,origin="native_remux" if path.parent==remux else "mpeg_group",commands={})
        flags=["-v","error","-show_entries","stream=index,codec_name,codec_tag_string,width,height,pix_fmt,nb_frames,extradata_size","-of","json",path]
        meta=[command([p/"ffprobe",*flags]) for p in programs]
        assert (meta[0].returncode,meta[0].stdout)==(meta[1].returncode,meta[1].stdout)
        row['streams']=json.loads(meta[0].stdout)['streams']
        for pipe in (False,True):
            args=["-v","error","-i","pipe:0" if pipe else path,"-map","0:v:0","-c:v","copy","-bsf:v","vvc_mp4toannexb","-f","vvc","pipe:1"]
            runs=[command([p/"ffmpeg",*args],path.read_bytes() if pipe else None) for p in programs]
            status,content=runs[0].returncode,runs[0].stdout
            assert (status,content)==(runs[1].returncode,runs[1].stdout),path
            if not pipe:assert content==wire,(path,len(content),len(wire))
            row['commands']["pipe" if pipe else "file"]=[status,len(content)]
        annex=work/(path.stem+".vvc");annex.write_bytes(wire)
        row['container_decode']=streams(clients,path,work)
        row['annex_decode']=streams(clients,annex,work)
        annex.unlink()
        (records/(row['origin']+"-"+path.stem+".json")).write_text(json.dumps(row)+"\n")
        return row
    with ThreadPoolExecutor(2) as pool:rows=list(pool.map(film,movies))
    return dict(fate=targets,media=rows)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("build","work","samples"):p.add_argument("--"+x,type=Path,required=True)
    p.add_argument("--sanitize",action="store_true");a=p.parse_args();w=a.work.resolve();w.mkdir(parents=True,exist_ok=True)
    result=grade(a.build.resolve(),w,a.samples.resolve(),a.sanitize);(w/"media.json").write_text(json.dumps(result,indent=2)+"\n")
    rows=result['media'];print(len(result['fate']),"FATE targets",len(rows),"movies",sum(r['packets'] for r in rows),"packets",sum(r['annex_bytes'] for r in rows),"Annex B bytes",sum(r['annex_decode']['bytes'] for r in rows),"decoded elementary plane bytes")
