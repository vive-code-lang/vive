"""Compare real Sony Wave64, RIFF, SMV and IEC61937 registration paths against FFmpeg 8.1.1."""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from w64 import fixtures, packet_fixtures
from upstream.registered_client import compile_recipe, link_client, registered_object
from upstream.packages.w64 import packages
from upstream.packages.wav_input import package as input_provider
from upstream.packages.wav_packet import package as packet_provider


def programs(stock, work, native):
    link = work / "link"
    pkgs = (*packages, packet_provider, input_provider)
    archives = []
    by_unit = defaultdict(list)
    for pkg in pkgs:
        rel = Path(pkg.caller + ".c")
        archives.append(pkg.library(link, native, compile_recipe(stock, rel)[0], CORE / "runtime"))
        by_unit[rel].append(pkg)
    packet_hooks = Path("libavformat/utils.c")
    patches = [*(PORT / pkg.patch for pkg in pkgs), PORT / "avformat/packet/ffmpeg.patch"]
    for rel in (*by_unit, packet_hooks):
        dest = work / rel
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(stock / "src" / rel, dest)
    for patch in patches:
        subprocess.run(["git","apply","--exclude=configure",patch],cwd=work,check=True,
                       env={**os.environ,"GIT_CEILING_DIRECTORIES":str(work)})
    normal = {}
    switches = {}
    for rel in (*by_unit, packet_hooks):
        opts = ["-I" + str(link), *("-DCONFIG_LIBVIVE_" + p.feature.upper().replace("-", "_") + "=1"
                                     for p in by_unit.get(rel, []))]
        switches[rel] = opts
        normal[rel] = registered_object(stock, rel, work/rel, work/rel.with_suffix(".o"), *opts)
    cli = {}
    for name in ("ffmpeg", "ffprobe"):
        recipe = subprocess.check_output(["make","-snW","libavformat/libavformat.a","V=1",name+"_g"],cwd=stock,text=True)
        cmd = shlex.split(next(line for line in recipe.splitlines() if f" -o {name}_g " in line))
        i = cmd.index(name + "_g")
        exe = work / name
        cmd[i:i+1] = [exe, *normal.values()]
        subprocess.run([*cmd,*archives],cwd=stock,check=True)
        cli[name] = (stock/name, exe)
    for role, pkg, hooks in (("demux",packages[0],("av_malloc","av_free","avio_get_str16le","av_dict_set")),
                             ("mux",packages[1],("ff_put_wav_header",))):
        rel = Path(pkg.caller + ".c")
        cli[role] = []
        for arm in ("stock","surface"):
            original = arm == "stock"
            obj = registered_object(stock,rel,(stock/"src"/rel if original else work/rel),work/(role+arm+".o"),
                                    *(("-D"+name+"=w64_test_"+name) for name in hooks),
                                    *([] if original else switches[rel]))
            objs = [obj] if original else [obj,*(v for k,v in normal.items() if k!=rel)]
            cli[role].append(link_client(stock,HERE/role/"api.c",work/(role+"-"+arm),objs,[] if original else archives))
    return cli


def check(stock, work, native, samples):
    apps = programs(stock,work,native)
    inputs = fixtures.media(work/"fixtures",stock,samples/"w64/w64-pcm16.w64")
    packets = packet_fixtures.media(work/"packets",stock,samples)
    stats = Counter()

    def pair(group, name, args, wire=None, env=None):
        arms = []
        for exe in apps[name]:
            # Preserve the input pipe under test. Files for the two output
            # streams prevent a verbose demuxer filling stdout while the caller
            # is writing packet data into a full stdin pipe.
            with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
                result = subprocess.run([exe,*args],input=wire,stdout=out,stderr=err,env=env)
                out.seek(0); err.seek(0)
                arms.append(subprocess.CompletedProcess(result.args,result.returncode,out.read(),err.read()))
        a,b = arms
        assert a.returncode >= 0 and (a.returncode,a.stdout)==(b.returncode,b.stdout), (
            group,name,args,a.returncode,b.returncode,len(a.stdout),len(b.stdout),
            a.stdout[:225],b.stdout[:225],a.stderr[:260],b.stderr[:260])
        stats[group] += 1
        return a

    show = "format=format_name:format_tags:stream=index,codec_name,codec_type,sample_rate,channels,duration_ts,time_base:packet=stream_index,pts,dts,pos,duration,size,flags"
    for name,(file,expected) in inputs.items():
        for carrier in ("file","pipe"):
            arg,wire=(file,None) if carrier=="file" else ("pipe:0",file.read_bytes())
            pair("header_and_packet_fields","ffprobe",["-v","error","-show_entries",show,"-of","json",arg],wire)
            pcm=pair("decoded_audio","ffmpeg",["-v","error","-i",arg,"-map","0:a:0","-f","s16le","pipe:1"],wire)
            if expected[carrier] is not None:
                assert pcm.returncode==0 and pcm.stdout==expected[carrier],(name,carrier,pcm.returncode,len(pcm.stdout),len(expected[carrier]))
        if name in ("repair-align","summary-before","summary-failure","two-data","two-data-with-tag","bad-before-24","bad-after-24","snd-s16le-2"):
            for quantum in (1,7,257):
                for seek in (0,1):
                    for at in (-1,17,1031):
                        assert not pair("short_avio","demux",["io",file,str(quantum),str(seek),"1",str(at)]).returncode
    for role,file in (("summary-rebind",inputs["summary-before"][0]),("format-rebind",inputs["repair-align"][0])):
        assert not pair("rebind","demux",[role,file]).returncode
    for case,msg in (("ALLOC",b"summary allocation failed"),("READ",b"failed summary text released"),
                     ("STORE",b"summary dictionary consumed text on failure")):
        for seek in (0,1):
            result=pair("summary_fault","demux",["io",inputs["summary-failure"][0],"7",str(seek),"1","-1"],
                        env={**os.environ,"W64_FAIL_"+case:"1"})
            assert msg in result.stderr

    for name,file in packets.items():
        for pipe in (False,True):
            arg,wire=("pipe:0",file.read_bytes()) if pipe else (file,None)
            pair("shared_packet_fields","ffprobe",["-v","error","-show_entries",show,"-of","json",arg],wire)
            pair("shared_audio","ffmpeg",["-v","error","-i",arg,"-map","0:a:0","-f","s16le","pipe:1"],wire)
            if "smv" in name:
                pair("smv_video","ffmpeg",["-v","error","-threads","1","-i",arg,"-map","0:v:0","-threads","1","-f","framecrc","pipe:1"],wire)
            if name.startswith("fate") or "multi" in name:
                for timestamp in ("0.001","0.023","1.75"):
                    pair("shared_seek","ffmpeg",["-v","error","-ss",timestamp,"-i",arg,"-t","0.009","-map","0:a:0","-f","s16le","pipe:1"],wire)
    original = inputs["snd-s16le-2"][0]
    for code in ("pcm_s16le","pcm_s24le","pcm_f32le","pcm_alaw","pcm_mulaw","adpcm_ima_wav","adpcm_ms","ac3"):
        for pipe in (False,True):
            for stream in (False,True):
                payloads=[]
                for arm,app in enumerate(apps["ffmpeg"]):
                    dest=work/(str(arm)+".w64")
                    command=[app,"-nostdin","-v","error","-y","-i","pipe:0" if pipe else original,"-ar","48000",
                             "-c:a",code,"-f","w64","pipe:1" if stream else dest]
                    result=subprocess.run(command,input=original.read_bytes() if pipe else None,capture_output=True,check=True)
                    payloads.append(result.stdout if stream else dest.read_bytes())
                assert payloads[0]==payloads[1] and payloads[0].startswith(fixtures.RIFF),(code,pipe,stream)
                cross = pair("crossdecode","ffmpeg",["-v","error","-i","pipe:0","-f","s16le","pipe:1"],payloads[0])
                stats["crossdecode_pcm" if cross.stdout else "crossdecode_empty"] += 1
                stats["mux_bytes"]+=1
    for codec in ("s16","alaw"):
        for capacity in (1,37,4096):
            for seekable in (0,1):
                for fault,seek,mode in ((-1,0,"direct"),(-1,0,"public"),(31,0,"public"),(-1,1,"direct"),(-1,0,"empty")):
                    rows=[]
                    for arm,app in enumerate(apps["mux"]):
                        dest=work/(str(arm)+".bin")
                        result=subprocess.run([app,dest,"w64",codec,str(capacity),str(seekable),str(fault),str(seek),mode],capture_output=True,check=True)
                        rows.append((result.stdout,dest.read_bytes()))
                    assert rows[0]==rows[1],(codec,capacity,seekable,fault,seek,mode)
                    stats["mux_avio"]+=1
        def sparse(exe):
            path=work/"sparse.w64"
            result=subprocess.run([exe,path,"w64",codec,"4096","1","-1","0","sparse"],capture_output=True,check=True)
            size=path.stat().st_size
            assert size >= 1 << 32
            with path.open("rb") as stream:
                head=stream.read(256);stream.seek(size-256);tail=stream.read(256)
            return size,head,tail,result.stdout
        assert sparse(apps["mux"][0])==sparse(apps["mux"][1])
        stats["sparse_4GiB"]+=1
    return dict(stats)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("samples",type=Path)
    parser.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result=check(args.stock.resolve(),Path(tmp),args.native.resolve(),args.samples.resolve())
        print(json.dumps(result))
        if args.report:args.report.write_text(json.dumps(result,indent=2)+"\n")
