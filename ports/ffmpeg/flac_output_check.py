"""Decode standalone Vive FLAC files and live streams with FFmpeg and reference libFLAC."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import select
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "upstream"))
from flac_encode_check import profile_input, streaminfo
from reference import CACHE, RELEASE, REVISION

BLOCK = 4096


def send_bytes(fd, data):
    try:
        with os.fdopen(fd, "wb") as pipe:
            pipe.write(data)
    except BrokenPipeError:
        pass


def checked(args, **kw):
    data = kw.pop("input", None)
    if data is None:
        r = subprocess.run(args, capture_output=True, **kw)
    else:
        # A full FLAC block can fill both macOS pipes. Drain stdout while
        # a separate writer feeds stdin, even if a pipe write blocks.
        read_fd, write_fd = os.pipe()
        with ThreadPoolExecutor(1) as io:
            with os.fdopen(read_fd, "rb") as src:
                sent = io.submit(send_bytes, write_fd, data)
                r = subprocess.run(args, stdin=src, capture_output=True, **kw)
            sent.result()
    if r.returncode:
        raise RuntimeError(r.stderr.decode(errors="replace"))
    return r.stdout


def decode(ffmpeg, flac, packet, pcm):
    got = checked([ffmpeg, "-v", "error", "-xerror", "-f", "flac", "-i", "pipe:0",
                   "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], input=packet)
    assert got == pcm
    got = checked([flac, "--totally-silent", "--decode", "--stdout", "--force-raw-format",
                   "--endian=little", "--sign=signed", "-"], input=packet)
    assert got == pcm


def command(cli, ch, rate, source, dest, fmt="s16le"):
    return [cli, "-y", "-f", fmt, "-ac", str(ch), "-ar", str(rate), "-i", source,
            "-c:a", "flac", "-f", "flac", dest]


def packet_rows(ffprobe, packet):
    j = json.loads(checked([ffprobe, "-v", "error", "-f", "flac", "-show_packets", "-show_entries",
                            "packet=pts,duration,size,pos","-of","json","pipe:0"], input=packet))
    return [(int(p["pts"]),int(p["duration"]),int(p["size"]),int(p["pos"])) for p in j.get("packets",())]


def wav(pcm, ch, rate, bits=16, layout=None):
    # Include a padded ancillary chunk after the PCM data to ensure the stream
    # honors the checked RIFF data length rather than reading through EOF.
    align = ch * (bits // 8)
    fmt = struct.pack("<HHIIHH", 1 if layout is None else 0xfffe, ch, rate, rate*align, align, bits)
    if layout is not None:
        pcm_guid = bytes.fromhex("0100000000001000800000aa00389b71")
        fmt += struct.pack("<HHI", 22, bits, layout) + pcm_guid
    extra = b"JUNK" + struct.pack("<I", 3) + b"abc\0"
    body = (b"WAVEfmt " + struct.pack("<I",len(fmt)) + fmt + b"data" + struct.pack("<I",len(pcm)) +
            pcm + bytes(len(pcm) & 1) + extra)
    return b"RIFF" + struct.pack("<I",len(body)) + body


def matrix(cli, ffmpeg, ffprobe, flac, temp):
    rows = []
    cases = [(1, 44100, 0, "constant"), (2, 12347, 1, "constant"), (1, 48000, 37, "ramp"),
             (2, 44100, BLOCK, "noise"), (1, 48000, 2*BLOCK+5, "noise"), (2, 44100, 3*BLOCK+37,"texture")]
    for ch, rate, n, shape in cases:
        pcm = profile_input(ch,n,shape)
        raw = temp / "input.raw"; raw.write_bytes(pcm)
        dest = temp / "output.flac"
        checked(command(cli,ch,rate,raw,dest))
        file = dest.read_bytes()
        info = streaminfo(file)
        packets = packet_rows(ffprobe,file)
        sizes = [row[2] for row in packets]
        assert (info["samples"],info["channels"],info["rate"],info["bits"]) == (n,ch,rate,16)
        assert info["min_block"] == info["max_block"] == BLOCK
        assert (info["min_bytes"],info["max_bytes"]) == (min(sizes,default=0),max(sizes,default=0))
        assert info["md5"] == hashlib.md5(pcm).hexdigest()
        assert [(p,d) for p,d,_,_ in packets] == [(i,min(n-i,BLOCK)) for i in range(0,n,BLOCK)]
        assert (packets[0][3] if packets else len(file)) == 42
        decode(ffmpeg,flac,file,pcm)
        assert checked([cli,"-f","flac","-i","-","-f","s16le","-"],input=file)==pcm
        # stdout redirected to a regular file is genuinely seekable.
        redirected = temp / "redirected.flac"
        with redirected.open("wb") as f:
            subprocess.run(command(cli,ch,rate,"-","-"),input=pcm,stdout=f,check=True)
        assert redirected.read_bytes() == file
        streamed = checked(command(cli,ch,rate,"-","-"),input=pcm)
        live = streaminfo(streamed)
        assert (live["samples"],live["min_bytes"],live["max_bytes"],live["md5"]) == (0,0,0,"00"*16)
        assert live["rate"]==rate and live["channels"]==ch and live["min_block"]==live["max_block"]==BLOCK
        assert streamed[42:] == file[42:]
        decode(ffmpeg,flac,streamed,pcm)
        wave = wav(pcm,ch,rate)
        wav_path = temp / "input.wav"; wav_path.write_bytes(wave)
        for src in (wav_path,"-"):
            checked(command(cli,1,8000,src,dest,fmt="wav"),input=wave if src=="-" else None)
            assert dest.read_bytes() == file
        if n >= 2*BLOCK:
            start,end = BLOCK+7, BLOCK+58
            seek = checked([flac,"--totally-silent","-d","--stdout","--force-raw-format","--endian=little",
                            "--sign=signed",f"--skip={start}",f"--until={end}",dest])
            assert seek == pcm[start*ch*2:end*ch*2]
        rows.append(dict(channels=ch,rate=rate,samples=n,source_bytes=len(pcm),file_bytes=len(file),
                         sample_pts=[(p,d) for p,d,_,_ in packets],frame_bytes=sizes,seekable_info=info))
    return rows


def read_before_eof(fd, count, timeout=5):
    out=bytearray(); deadline=time.monotonic()+timeout
    while len(out)<count:
        ready,_,_=select.select([fd],[],[],max(0,deadline-time.monotonic()))
        assert ready, f"only {len(out)} of {count} live bytes arrived while stdin stayed open"
        chunk=os.read(fd,count-len(out))
        assert chunk
        out.extend(chunk)
    return bytes(out)


def pipe_progress(cli,ffmpeg,ffprobe,flac,temp):
    ch=2;rate=48000
    pcm=profile_input(ch,BLOCK+41,"texture"); split=BLOCK*ch*2
    dest=temp/"known.flac"
    checked(command(cli,ch,rate,"-",dest),input=pcm)
    size=packet_rows(ffprobe,dest.read_bytes())[0][2]
    with subprocess.Popen(command(cli,ch,rate,"-","-"),stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,bufsize=0) as proc:
        try:
            head=read_before_eof(proc.stdout.fileno(),42)
            assert streaminfo(head)["samples"]==0 and proc.poll() is None
            assert proc.stdin.write(pcm[:split])==split
            first=read_before_eof(proc.stdout.fileno(),size)
            assert proc.poll() is None
            decode(ffmpeg,flac,head+first,pcm[:split])
            assert proc.stdin.write(pcm[split:])==len(pcm)-split
            proc.stdin.close()
            tail=proc.stdout.read()
            assert proc.wait(timeout=5)==0,proc.stderr.read()
            decode(ffmpeg,flac,head+first+tail,pcm)
        finally:
            if proc.poll() is None:
                proc.kill();proc.wait()
    return dict(header_before_any_input=42,complete_frame_before_input_eof=len(first),
                pcm_samples_before_eof=BLOCK,final_samples=BLOCK+41)


def errors(cli, ffmpeg, ffprobe, flac, temp):
    ch=2;rate=44100
    rejected={}
    for name,raw in (("partial_sample",b"\xaa"),("partial_stereo",b"\0\0")):
        p=subprocess.run(command(cli,ch,rate,"-","-"),input=raw,capture_output=True)
        assert p.returncode and not packet_rows(ffprobe,p.stdout)
        rejected[name]=p.returncode
    first=profile_input(ch,BLOCK,"ramp")
    p=subprocess.run(command(cli,ch,rate,"-","-"),input=first+b"\0",capture_output=True)
    assert p.returncode and len(packet_rows(ffprobe,p.stdout))==1
    decode(ffmpeg,flac,p.stdout,first)
    rejected["incomplete_tail_after_one_published_frame"]=p.returncode
    for name,args,data in (
        ("unsupported_input",[cli,"-f","alaw","-i","-","-f","flac","-"],b"\0"),
        ("incorrect_output_codec",[cli,"-f","s16le","-i","-","-c:a","pcm_s16le","-f","flac","-"],b""),
        ("rate_outside_streaminfo",[cli,"-f","s16le","-ar","1048576","-i","-","-f","flac","-"],b"\0\0"),
        ("malformed_wav",[cli,"-f","wav","-i","-","-f","flac","-"],b"RIFF")):
        p=subprocess.run(args,input=data,capture_output=True)
        assert p.returncode and not p.stdout, name
        rejected[name]=p.returncode
    same=temp/"same.raw";same.write_bytes(first)
    p=subprocess.run(command(cli,ch,rate,same,same),capture_output=True)
    assert p.returncode and same.read_bytes()==first
    rejected["same_input_and_output"]=p.returncode
    with same.open("ab") as appended:
        p=subprocess.run(command(cli,ch,rate,same,"-"),stdout=appended,stderr=subprocess.PIPE)
    assert p.returncode and same.read_bytes()==first
    rejected["stdout_appended_to_input"]=p.returncode
    with subprocess.Popen(command(cli,ch,rate,same,"-"),stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc:
        proc.stdout.close()
        assert proc.wait(timeout=5)!=0
        rejected["closed_output_pipe"]=proc.returncode
    return rejected


def direct_header(cli, temp, cc):
    lib=temp/"libheader.so"
    subprocess.run([cc,"-shared",cli.parent/"flac_output_header.o","-o",lib],check=True)
    word=C.c_uint64
    call=C.CDLL(str(lib)).vive_flac_output_header
    call.restype=C.c_bool
    call.argtypes=[C.c_void_p,C.c_size_t,C.c_void_p,C.c_size_t,*([word]*8),C.POINTER(word)]
    digest=bytes(range(16));src=C.create_string_buffer(digest)
    cases=[("max_fields",42,16,8,1048575,32,0,65535,10,0xffffff,(1<<36)-1),
           ("short_header",41,16,2,44100,16,0,4096,0,0,0),("short_digest",42,15,2,44100,16,0,4096,0,0,0),
           ("sample_overflow",42,16,2,44100,16,0,4096,1,2,1<<36),("inverted_frame_bounds",42,16,2,44100,16,0,4096,17,16,1),
           ("frame_width",42,16,2,44100,16,0,4096,0,1<<24,0),("short_block",42,16,2,44100,16,0,15,0,0,0),
           ("short_comment",102,16,1,44100,8,0x20000,4096,0,0,0),
           ("speaker_count",103,16,1,44100,8,3,4096,0,0,0),("reserved_speaker",103,16,1,44100,24,0x40000,4096,0,0,0),
           ("depth",103,16,3,44100,20,0,4096,0,0,0),("channels",103,16,9,44100,32,0,4096,0,0,0)]
    for name,cap,dlen,ch,rate,bits,mask,block,lo,hi,total in cases:
        out=(C.c_uint8*(cap+2))(*([165]*(cap+2)));written=word(0xadcb951237)
        ok=call(C.byref(out,1),cap,src,dlen,ch,rate,bits,mask,block,lo,hi,total,C.byref(written))
        if name=="max_fields":
            assert ok and written.value==42 and out[0]==out[-1]==165
            assert streaminfo(bytes(out)[1:-1])==dict(min_block=65535,max_block=65535,min_bytes=10,
                        max_bytes=(1<<24)-1,rate=1048575,channels=8,bits=32,samples=(1<<36)-1,md5=digest.hex())
        else:
            assert not ok and written.value==0xadcb951237 and bytes(out)==b"\xa5"*(cap+2),name
    return [c[0] for c in cases]


def sanitized_replay(ffmpeg, ffprobe, flac, temp, cc, release):
    # Build a separate normal standalone host with both sanitizers enabled.
    from flac_output_wide_check import wide_errors, wide_live, wide_matrix
    driver = temp / "sanitizing-cc"
    driver.write_text("#!/bin/sh\nexec " + shlex.quote(cc) +
                      ' -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer "$@"\n')
    driver.chmod(0o755)
    out = temp / "sanitized"
    checked([sys.executable, HERE / "build.py", "--audio-only", "--out", out, "--cc", driver])
    app = out / "vive-ffmpeg"
    streams = matrix(app, ffmpeg, ffprobe, flac, temp)
    live = pipe_progress(app, ffmpeg, ffprobe, flac, temp)
    refused = errors(app, ffmpeg, ffprobe, flac, temp)
    wide = wide_matrix(app, ffmpeg, ffprobe, flac, temp)
    wide_pipe = wide_live(app, ffmpeg, ffprobe, flac, temp)
    wide_refused = wide_errors(app, temp)
    assert streams == release["streams"] and live == release["live"] and refused.keys() == release["errors"].keys()
    assert wide == release["wide_streams"] and wide_pipe == release["wide_live"] and wide_refused == release["wide_errors"]
    return {"sanitizers": ["address", "undefined"], "stream_cases": len(streams),
            "pipe_before_eof": live, "refusal_cases": len(refused),
            "wide_matched_stream_cases": len(wide), "wide_pipe_before_eof": wide_pipe, "wide_refusals": wide_refused}


def main():
    from flac_output_wide_check import owner_allocation, pcm_guards, wide_errors, wide_live, wide_matrix
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cli",type=Path,default=CACHE/"standalone-flac-output/vive/vive-ffmpeg")
    p.add_argument("--reference",type=Path,default=CACHE/"vive-flac-encode/stock/ffmpeg")
    default=shutil.which("flac") or CACHE/"flac-output-libflac/build/src/flac/flac"
    p.add_argument("--libflac",type=Path,default=default)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    cli,ffmpeg,flac=a.cli.resolve(),a.reference.resolve(),a.libflac.resolve()
    ffprobe=ffmpeg.parent/"ffprobe"
    version=checked([ffmpeg,"-version"]).decode().splitlines()[0]
    assert version.startswith(f"ffmpeg version {RELEASE} ")
    with tempfile.TemporaryDirectory(prefix="vive-flac-output-") as d:
        temp=Path(d)
        report=dict(ffmpeg=version,ffmpeg_revision=REVISION,libflac=checked([flac,"--version"]).decode().strip(),
                    block_samples=BLOCK,streams=matrix(cli,ffmpeg,ffprobe,flac,temp),
                    live=pipe_progress(cli,ffmpeg,ffprobe,flac,temp),errors=errors(cli,ffmpeg,ffprobe,flac,temp),
                    metadata_abi=direct_header(cli,temp,a.cc),
                    wide_streams=wide_matrix(cli,ffmpeg,ffprobe,flac,temp),
                    wide_live=wide_live(cli,ffmpeg,ffprobe,flac,temp),wide_errors=wide_errors(cli,temp),
                    pcm_abi_cases=pcm_guards(cli,temp,a.cc),checked_allocation=owner_allocation(cli,temp,a.cc,flac))
        if a.sanitize:
            report["sanitizer_replay"] = sanitized_replay(ffmpeg, ffprobe, flac, temp, a.cc, report)
    if a.report:a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report["live"]))


if __name__=="__main__":
    main()
