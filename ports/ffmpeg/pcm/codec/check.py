"""Compare the real PCM codec callbacks, transports, and retained output references."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pcm.codec.build import CODECS
from upstream.avclient import client_link
from pcm.check import samples, convert


def run(argv, data=None):
    return subprocess.run(argv, input=data, capture_output=True, check=True)


def client(build, dest, source, archive=None):
    cmd=client_link(build)
    if archive:
        cmd[cmd.index("-lvive_pcm_codec")]=str(archive)
    pos=cmd.index("ffprobe_g")
    cmd[pos:pos+1]=[str(dest),"-std=c11","-I",str(build),"-I",str((build/"src").resolve()),str(source)]
    subprocess.run(cmd,cwd=build,check=True)
    return dest


def suite(root, work):
    work.mkdir(parents=True,exist_ok=True)
    binary={name:root/name for name in ("stock","vive")}
    life={name:client(build,work/("life-"+name),HERE/"lifetime.c") for name,build in binary.items()}
    api={name:client(build,work/("bytes-"+name),HERE.parent/"api.c") for name,build in binary.items()}
    framing={name:client(build,work/("framing-"+name),HERE/"framing.c") for name,build in binary.items()}
    lifetimes, widths, media, consumed = [], [], [], []
    for codec in CODECS:
        bits=int(re.search(r"\d+",codec)[0]); width=bits//8; native_width=4 if width==3 else width
        kind=codec[4]
        endian="big" if "be" in codec else "little"
        for ch,rate in [(1,8000),(2,44100),(9,48000)]:
            ref,got=[run([exe,codec,str(ch)]) for exe in framing.values()]
            assert (ref.stdout,ref.stderr)==(got.stdout,got.stderr)
            consumed.append(dict(codec=codec,channels=ch,reads=[list(map(int,s.split())) for s in got.stdout.splitlines()]))
            for direction in ("encode","decode"):
                for fail in (0,1):
                    for tail in ((0,1) if not fail and direction=="decode" and width*ch>1 else (0,)):
                        args=[direction,codec,str(ch),str(rate),str(tail),str(fail)]
                        ref,got=[run([exe,*args]) for exe in life.values()]
                        assert (ref.stdout,ref.stderr)==(got.stdout,got.stderr),(args,ref.stderr,got.stderr)
                        events=got.stderr.decode().splitlines()
                        final=list(map(int,events[-1].split()[1:]))
                        assert final[0]==final[1] and (final[0]==0 if fail else final[0]>0)
                        if not fail:
                            output_width=width if direction=="encode" else native_width
                            first=257*ch*output_width
                            assert len(got.stdout)==(257*2+7)*ch*output_width and got.stdout[:first]==got.stdout[-first:]
                            assert int(events[-2].split()[2])<final[0]
                        lifetimes.append(dict(args=args,events=events,bytes=len(got.stdout)))
                full_range=1 << (width*8)
                counts=(1,7,32,513,full_range) if ch==1 and width<=2 else (1,7,32,513)
                for n in counts:
                    in_width=width if direction=="decode" else native_width
                    values=range(full_range) if n==full_range else samples(in_width*8,n*ch,209+ch)
                    wire=b"".join(x.to_bytes(in_width,endian if direction=="decode" else sys.byteorder) for x in values)
                    ref,got=[run([exe,direction,codec,str(ch),str(len(wire))],wire) for exe in api.values()]
                    assert (ref.stdout,ref.stderr)==(got.stdout,got.stderr)
                    expected=convert(wire, kind, width*8, endian, direction=="encode")
                    assert got.stdout==expected,(codec,direction,ch,n)
                    widths.append(dict(codec=codec,direction=direction,channels=ch,samples=n,bytes=len(got.stdout)))
            raw=work/"source.s16le"
            raw.write_bytes(b"".join(x.to_bytes(2,"little") for x in samples(16,3059*ch,109)))
            fmt="wav" if codec in ("pcm_u8","pcm_s16le") else "mov" if codec=="pcm_s16be" else "nut"
            for input_pipe in (False,True):
                for output_pipe in (False,True):
                    containers=[]
                    for arm,build in binary.items():
                        exe=build/"ffmpeg"; dest=work/"result.media"
                        opts=["-v","error","-y","-threads","1","-fflags","+bitexact","-f","s16le",
                              "-ar",str(rate),"-ac",str(ch),"-i","pipe:0" if input_pipe else raw,
                              "-map","0:a","-c:a",codec,"-flags:a","+bitexact","-fflags","+bitexact","-f",fmt]
                        if fmt=="mov":
                            opts+=["-movflags","frag_keyframe+empty_moov+default_base_moof" if output_pipe else "+faststart"]
                        write=run([exe,*opts,"pipe:1" if output_pipe else dest],raw.read_bytes() if input_pipe else None)
                        coded=write.stdout if output_pipe else dest.read_bytes()
                        dest.write_bytes(coded)
                        meta=json.loads(run([build/"ffprobe","-v","error","-show_packets","-show_streams","-of","json",dest]).stdout)
                        decoded=run([exe,"-v","error","-i",dest,"-c:a","pcm_s16le","-f","s16le","pipe:1"]).stdout
                        streamed=run([exe,"-v","error","-i","pipe:0","-c:a","pcm_s16le","-f","s16le","pipe:1"],coded).stdout
                        assert streamed==decoded,(codec,ch,fmt)
                        containers.append((coded,meta,decoded))
                    assert containers[0]==containers[1],(codec,ch,input_pipe,output_pipe)
                    coded,meta,decoded=containers[1]
                    assert meta["streams"][0]["codec_name"]==codec and len(decoded)==len(raw.read_bytes())
                    if width>=2:
                        assert decoded==raw.read_bytes()
                    media.append(dict(codec=codec,channels=ch,rate=rate,stdin=input_pipe,stdout=output_pipe,
                                      format=fmt,packets=len(meta["packets"]),container_bytes=len(coded),decoded_bytes=len(decoded),
                                      decoded_from_file_and_pipe=True))
    return {"lifetime":lifetimes,"sample_bytes":widths,"containers":media,"consumed":consumed}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("build","work","report"):
        p.add_argument("--"+name,type=Path,required=True)
    args=p.parse_args()
    result=suite(args.build.resolve(),args.work.resolve())
    args.report.write_text(json.dumps(result,indent=2)+"\n")
    print({k:len(v) for k,v in result.items()})
