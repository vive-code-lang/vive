"""Grade AVC and FLAC track objects, packet bytes, and actual decoder initialization."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0,str(PORT))
from matroska.check import compare, run_probe
from pipe_test import pipe_output
from remux.check import good, same
from upstream.avclient import client_link


def make(stock, work, media):
    cases = {}
    for name, video, audio in (("avc-baseline-flac","baseline","flac"),
                               ("avc-high10-flac24-stereo","high10","wide"),
                               ("avc-high-pcm","high","copy"),
                               ("mpeg4-flac",None,"flac")):
        dest = work/(name+".mkv")
        cmd = [stock,"-v","error","-y"]
        if video:
            cmd += ["-framerate","25","-f","h264","-i",PORT/f"results/h264-idct/streams/{video}.h264"]
        cmd += ["-i",media,"-map","0:v:0","-map","1:a:0" if video else "0:a:0","-c:v","copy"]
        if video: cmd += ["-bsf:v","setts=pts=N*48000:dts=N*48000:duration=48000"]
        cmd += ["-c:a", "copy" if audio=="copy" else "flac"]
        if audio=="wide": cmd += ["-sample_fmt","s32","-ac","2","-ar","44100","-bits_per_raw_sample","24"]
        good([*cmd,"-f","matroska",dest])
        cases[name] = dest
    return cases


def build_oracle(stock, work, *, source=HERE/"codec_oracle.c", name="decode-only-packets"):
    exe = (work/name).resolve()
    link = client_link(stock.resolve())
    link[0] = os.environ.get("CC","cc")
    i = link.index("ffprobe_g")
    link[i:i+1] = [str(exe),"-std=c11","-O2","-I",str(stock.resolve()),
                   "-I",str((stock/"src").resolve()),str(source)]
    subprocess.run(link,cwd=stock,check=True)
    return exe


def grade(stock, app, client, oracle, path):
    report = compare(app,stock,path,decode=False)
    source = path.read_bytes()
    rows = run_probe(app,path,all_tracks=True)
    fields = json.loads(good([stock.with_name("ffprobe"),"-v","error","-show_entries",
                              "stream=codec_name,pix_fmt,bits_per_raw_sample","-of","json",path]).stdout)["streams"]
    decoded = {}
    for t,s in zip(rows["track"],fields):
        _, number, kind, _, _, raw_at, raw_len, _, _, codec, bits, at, size = t
        if codec not in (3,4): continue
        codec_name = s["codec_name"]
        data_args = ["-v","error","-f","matroska","-i",path,"-map","0:v:0" if kind==1 else "0:a:0",
                     "-c:v" if kind==1 else "-c:a","copy","-f","data","-"]
        frames = [source[p[7]:p[7]+p[8]] for p in rows["packet"] if p[3]==number]
        output = good([client,*data_args]).stdout
        same("real standard data mux output",output,good([stock,*data_args]).stdout)
        same("packet-only stream copy",output,b"".join(frames))
        init = source[at:at+size]
        envelope = struct.pack("<I",len(init))+init+b"".join(struct.pack("<I",len(f))+f for f in frames)
        from_packets = pipe_output([oracle,codec_name],envelope)
        if codec==3:
            opts=["-map","0:v:0","-fps_mode","passthrough","-pix_fmt",s["pix_fmt"],"-c:v","rawvideo",
                  "-threads:v","1","-f","rawvideo"]
        else:
            same("STREAMINFO normalization",(raw_at+8,34),(at,size))
            same("SOURCE stream depth",bits,int(s["bits_per_raw_sample"]))
            fmt = "s16le" if bits<=16 else "s32le"
            opts = ["-map","0:a:0","-c:a","pcm_"+fmt,"-f",fmt]
        baseline = good([stock,"-v","error","-i",path,*opts,"-"]).stdout
        same("decoder received checked init and buffers directly",from_packets,baseline)
        decoded[codec_name] = dict(raw_private=raw_len,decoder_init=len(init),units=len(frames),
                                   encoded_bytes=len(output),decoded_bytes=len(from_packets))
        wrong = "m4v" if codec==3 else "s16le"
        refused = subprocess.run([client,*data_args[:-3],"-f",wrong,"-"],capture_output=True)
        assert refused.returncode != 0 and not refused.stdout
    return {**report,"libavcodec_direct":decoded}


def malformed(probe_exe, client, path, work):
    data = path.read_bytes()
    tracks = {t[9]:t[5] for t in run_probe(probe_exe,path)["track"]}
    avc,flac = tracks[3],tracks[4]
    variants = {"avcc_version":(avc,2),"reserved_nal_size":(avc+4,0xfe),
                "missing_sps":(avc+5,0xe0),"oversize_sps":(avc+6,0x7f),
                "wrong_sps_type":(avc+8,0x68),"flac_signature":(flac,0),
                "first_flac_block_not_streaminfo":(flac+4,0x81),"short_streaminfo":(flac+7,33),
                "flac_track_rate_disagrees":(flac+18,0x0a),"flac_track_depth_disagrees":(flac+21,0xa0)}
    previous = b"hold existing destination\x00\xff"
    for name,(at,value) in variants.items():
        candidate = bytearray(data)
        assert candidate[at]!=value,name
        candidate[at]=value
        src=work/(name+".mkv"); src.write_bytes(candidate)
        args=[client,"-v","error","-y","-f","matroska","-i",src,"-map","0:a:0","-c:a","copy","-f","data"]
        dest=work/(name+".data"); dest.write_bytes(previous)
        for cmd in ([probe_exe,src],[*args,dest],[*args,"-"]):
            r=subprocess.run(cmd,capture_output=True,timeout=15)
            assert r.returncode==1 and not r.stdout and b"Sanitizer" not in r.stderr,(name,r.stderr)
        same("preserved on codec-private refusal",dest.read_bytes(),previous)
    return list(variants)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("stock-build","probe","client","media","work","report"):
        p.add_argument("--"+arg,type=Path,required=True)
    a=p.parse_args()
    a.work.mkdir(parents=True,exist_ok=True)
    stock=a.stock_build/"ffmpeg"
    oracle=build_oracle(a.stock_build,a.work)
    cases=make(stock,a.work,a.media)
    result={key:grade(stock,a.probe,a.client,oracle,path) for key,path in cases.items()}
    refusals=malformed(a.probe,a.client,cases["avc-baseline-flac"],a.work)
    a.report.write_text(json.dumps({"cases":result,"refusals":refusals},indent=2)+"\n")
    print(f"{len(result)} AVC/FLAC cases matched stock packets and decoded bytes; {len(refusals)} refusals")
if __name__=="__main__":
    main()
