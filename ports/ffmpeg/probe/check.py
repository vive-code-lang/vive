"""Compare the independent Vive probe with a pinned stock ffprobe on files and pipes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import struct

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from recode.av.check import CASES, make_input
from matroska.check import laced_files, manufactured
from matroska.codec_check import make as make_codec_tracks
from remux.check import probe

sys.path.insert(0, str(HERE))
from sections import check_sections

FORMAT = "filename,nb_streams,nb_programs,nb_stream_groups,format_name,format_long_name,start_time,duration,size,bit_rate,probe_score"
STREAM = "index,codec_name,codec_long_name,profile,level,codec_type,codec_tag_string,codec_tag,mime_codec_string,width,height,coded_width,coded_height,has_b_frames,sample_fmt,sample_rate,channels,channel_layout,bits_per_sample,initial_padding,time_base,start_pts,start_time,duration_ts,duration,bit_rate,nb_read_packets,extradata_size"
PACKET = "codec_type,stream_index,pts,pts_time,dts,dts_time,duration,duration_time,size,pos,flags"


def run(app, args, path, pipe=False, writer="json"):
    command=[app,"-v","error","-of",writer,*args,"pipe:0" if pipe else path]
    if not pipe:
        return subprocess.run(command,capture_output=True,timeout=30)
    # Keep both sides of a real pipe independent while the JSON writer can
    # expand a large input into a much larger packet hex dump.
    with subprocess.Popen(["cat",path],stdout=subprocess.PIPE) as source:
        with subprocess.Popen(command,stdin=source.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
            source.stdout.close()
            try: out,err=child.communicate(timeout=30)
            except subprocess.TimeoutExpired:
                child.kill(); child.communicate(); raise
            return subprocess.CompletedProcess(command,child.returncode,out,err)



def difference(a, b, at="root", subset=False):
    if isinstance(a, dict) and isinstance(b, dict):
        if not subset and set(a) != set(b): return f"{at}: keys differ: {set(a)^set(b)}"
        for k in a:
            if k not in b: return f"{at}: unexpected field {k}"
            result = difference(a[k], b[k], f"{at}.{k}", subset)
            if result: return result
    elif isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b): return f"{at}: {len(a)} vs {len(b)} rows"
        for i, (x, y) in enumerate(zip(a, b)):
            result = difference(x, y, f"{at}[{i}]", subset)
            if result: return result
    elif type(a) is not type(b) or a != b:
        return f"{at}: {str(a)[:120]!r} vs {str(b)[:120]!r}"


def match(app, stock, args, path, pipe, subset=False):
    left, right = [run(bin, args, path, pipe) for bin in (app, stock)]
    for result in (left, right):
        if result.returncode: raise AssertionError((path.name, args, result.stderr.decode()[:250]))
    observed, expected = json.loads(left.stdout), json.loads(right.stdout)
    diff = difference(observed, expected, subset=subset)
    if diff: raise AssertionError((path.name, "pipe" if pipe else "file", args, diff))
    return observed


def text_writers(app, stock, files, writers=None):
    writers = writers or ("default", "default=nk=1:nw=1", "compact", "compact=p=0:nk=1",
               "compact=s=@:p=1:e=none", "csv", "csv=nk=0:s=|",
               "json", "json=c=1", "xml", "xml=x=1")
    selections = (
        ("packet="+PACKET, []),
        ("stream=index,codec_name,profile,codec_type,codec_tag_string,codec_tag,width,height,has_b_frames,sample_rate,channels,start_time,duration,nb_read_packets:stream_disposition=default,comment:stream_tags=language,title", ["-count_packets"]),
        ("format=filename,nb_streams,format_name,start_time,duration,size,bit_rate,probe_score:format_tags=title,encoder", []),
        ("packet=stream_index,pos,size,data", ["-show_data","-select_streams","v:0"]),
        ("stream=index,extradata,extradata_size", ["-show_data"]),
    )
    count=0
    for path in files:
        for pipe in (False,True):
            for fields,extra in selections:
                for writer in writers:
                    for option in ("auto","never","always"):
                        args=["-show_optional_fields",option,"-show_entries",fields,*extra]
                        got=run(app,args,path,pipe,writer)
                        expected=run(stock,args,path,pipe,writer)
                        if got.returncode or expected.returncode or got.stdout!=expected.stdout:
                            raise AssertionError((path.name,pipe,writer,option,fields,
                                                  got.stderr[:160],expected.stderr[:160]))
                        count+=1
    return {"stock_byte_matches":count,"writers":list(writers),"fixtures":[p.name for p in files]}


def repeated_entries(app, stock, path):
    options = [
        ["-show_entries", "stream=index:stream=codec_name:"],
        ["-show_entries", "stream=index", "-show_entries", "stream=codec_type:stream="],
        ["-show_entries", "stream:stream=index"],
        ["-show_entries", "format_tags=title:stream_disposition=default:format_tags=encoder"],
        ["-show_entries", ""],
    ]
    comparisons = 0
    for pipe in (False, True):
        for args in options:
            got, ref = (run(binary, args, path, pipe, "json") for binary in (app, stock))
            if got.returncode != ref.returncode or got.stdout != ref.stdout:
                raise AssertionError((path.name, args, pipe, got.returncode, ref.returncode, got.stdout[:800], ref.stdout[:800]))
            comparisons += 1
    return comparisons


def wave(ffmpeg, work, codec, channels, samples):
    width = {"u8": 1, "s16le": 2, "s24le": 3, "s32le": 4}[codec]
    f = work / f'PCM {codec} "{channels}" \\sample.wav'
    payload = bytes((i*17+i//3) % 256 for i in range(samples*channels*width))
    subprocess.run([ffmpeg, "-v", "error", "-y", "-f", codec, "-ar", "48000", "-ac", str(channels),
                    "-i", "pipe:0", "-map_metadata", "-1", "-fflags", "+bitexact", "-c:a", "pcm_"+codec, f],
                   input=payload, check=True)
    return f


def codec_cases(ffmpeg, stock, work, original):
    made=make_codec_tracks(ffmpeg,work,original)
    paths=list(made.values())
    high=work/"avc-high-pcm.mkv"
    def fields(section, keys):
        cmd=[stock,"-v","error","-of","json","-select_streams","v:0","-show_entries",section+"="+keys,high]
        return json.loads(subprocess.check_output(cmd))[section+"s"]
    frames=fields("frame","pkt_pos")
    packets=fields("packet","pos,pts")
    assert len(packets)==len(frames) and len({f["pkt_pos"] for f in frames})==len(packets)
    display={int(f["pkt_pos"]):i*40 for i,f in enumerate(frames)}
    data=bytearray(high.read_bytes()); clocks=[]
    for packet in packets:
        pos=int(packet["pos"]); offset=pos+9-data[pos].bit_length(); stamp=display[pos]
        relative=int.from_bytes(data[offset:offset+2],"big",signed=True)
        data[offset:offset+2]=(relative+stamp-packet["pts"]).to_bytes(2,"big",signed=True)
        clocks.append(stamp)
    assert any(a>b for a,b in zip(clocks,clocks[1:]))
    reordered=work/"real-display-order.mkv"; reordered.write_bytes(data); paths.append(reordered)
    cropped=work/"cropped-sps.mkv"
    subprocess.run([ffmpeg,"-v","error","-y","-i",high,"-map","0","-c","copy","-bsf:v",
                    "h264_metadata=crop_right=2:crop_bottom=2",cropped],check=True)
    paths.append(cropped)
    return paths


def corrupt_codec_packet(stock, source, kind, changed_sps=False):
    # Use the first elementary-unit position and size from independently
    # demuxed stock data. Locate that complete packet uniquely in the input.
    packet=json.loads(subprocess.check_output([stock,"-v","error","-of","json","-select_streams",kind,
            "-show_entries","packet=data,size","-show_data",source]))["packets"][0]
    from remux.check import dump_bytes
    payload=dump_bytes(packet["data"]); data=bytearray(source.read_bytes())
    at=data.find(payload); assert at>=0 and data.find(payload,at+1)<0
    if changed_sps:
        assert payload[4]&31==7
        data[at+7]^=1  # Modify the in-band SPS level only. CodecPrivate is unchanged.
    elif kind=="v": data[at:at+4]=(len(payload)+1).to_bytes(4,"big")
    else: data[at]=0
    return bytes(data)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--app", type=Path, required=True)
    p.add_argument("--stock", type=Path, required=True, help="directory containing ffprobe and ffmpeg")
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--report", type=Path)
    p.add_argument("--codecs", action="store_true", help="include AVC/FLAC fixtures, reorder and crop")
    p.add_argument("--writers", action="store_true", help="compare default, compact, CSV, JSON and XML bytes")
    p.add_argument("--hierarchy", action="store_true", help="compare flat and INI text, hierarchy and escaping")
    p.add_argument("--sections", action="store_true", help="also compare chapter and error records")
    p.add_argument("--aiff", action="store_true", help="include AIFF and AIFF-C PCM file/pipe records")
    p.add_argument("--aiff-writer", type=Path, help="actual vive-aiff executable for finite stdout fixtures")
    a = p.parse_args(); a.work.mkdir(parents=True, exist_ok=True)
    stock = a.stock / "ffprobe"; ffmpeg = a.stock / "ffmpeg"
    cases = [wave(ffmpeg, a.work, codec, ch, n) for codec,ch,n in (("u8",1,6190),("s16le",2,6190),("s24le",1,6190),("s32le",6,6190))]
    for name, params in CASES.items(): cases.append(make_input(ffmpeg, a.work, name, *params)[0])
    original=cases[4]
    base=probe(stock,original,nofill=True)
    shaped=manufactured(a.work,base)[0]
    cases.extend([shaped,*[row[0] for row in laced_files(a.work,base).values()]])
    multiple=a.work/'three tracks 雪.mkv'
    metadata='quoted "name"\nsecond line\t\\ path 雪'
    if a.hierarchy: metadata+=' `argv` ${HOME} #=:\b\f\r'
    subprocess.run([ffmpeg,"-v","error","-y","-i",original,"-map","0:v","-map","0:a","-map","0:a","-c","copy",
                    "-metadata","title="+metadata,"-metadata:s:a:1","title="+metadata,
                    "-metadata:s:a:1","language=fra","-disposition:a:1","default+comment",multiple],check=True)
    cases.append(multiple)
    for codec in ("pcm_alaw","pcm_mulaw"):
        f=a.work/(codec+".wav")
        subprocess.run([ffmpeg,"-v","error","-y","-i",cases[1],"-c:a",codec,"-metadata","title="+metadata,f],check=True)
        cases.append(f)
    rf64=a.work/"stock-rf64.wav"
    subprocess.run([ffmpeg,"-v","error","-y","-i",cases[2],"-rf64","always","-c","copy",rf64],check=True)
    bw64=a.work/"broadcast-bw64.wav"; bw64.write_bytes(b"BW64"+rf64.read_bytes()[4:])
    rifx=a.work/"big-endian-rifx.wav"; data=b"\x02\x01"*6190
    chunks=b"fmt "+struct.pack(">IHHIIHH",16,1,1,48000,96000,2,16)+b"data"+struct.pack(">I",len(data))+data
    rifx.write_bytes(b"RIFX"+struct.pack(">I",len(chunks)+4)+b"WAVE"+chunks)
    # A seekable RF64 can expose the pad octet to the packet API. Duration
    # counts only the three complete 24-bit samples in the ten-byte packet.
    odd=a.work/"odd-width-rf64.wav"
    subprocess.run([ffmpeg,"-v","error","-y","-f","s24le","-ar","48000","-ac","1","-i","pipe:0","-rf64","always","-c","copy",odd],input=bytes(range(9)),check=True)
    cases.extend((rf64,bw64,rifx,odd))
    additional=codec_cases(ffmpeg,stock,a.work,original) if a.codecs else []
    cases.extend(additional)
    projections = [
        ("all", ["-show_entries", f"format={FORMAT}:stream={STREAM}:packet={PACKET}"], False),
        ("audio", ["-select_streams", "a:0", "-show_entries", f"stream={STREAM}:packet={PACKET}"], False),
        ("video", ["-select_streams", "v:0", "-show_entries", f"stream={STREAM}:packet={PACKET}"], False),
        ("tags", ["-show_entries","stream=index:stream_tags:stream_disposition:format_tags"],False),
        ("tag_selection", ["-show_entries","format_tags=encoder,title:stream_disposition=default,comment:stream_tags=language,title"],False),
        ("count", ["-count_packets", "-show_entries", "stream=index,codec_name,nb_read_packets"], False),
        ("private", ["-show_data", "-show_entries", "stream=index,extradata,extradata_size"], False),
        ("contents", ["-show_data", "-show_entries", "packet=stream_index,pos,size,data"], False),
        ("sections", ["-show_format", "-show_streams", "-show_packets"], True),
    ]
    summary=[]
    for path in cases:
        observations={}
        for pipe in (False,True):
            for name,args,subset in projections:
                d=match(a.app,stock,args,path,pipe,subset)
                if name=="all": observations["pipe_packets" if pipe else "file_packets"]=len(d["packets"])
        summary.append({"file":path.name,**observations})
    # A reserved flag in the last physical Block fails after the earlier
    # packets have passed admission. The caller must still receive no rows.
    packets=json.loads(subprocess.check_output([stock,"-v","error","-show_entries","packet=pos","-of","json",original]))["packets"]
    damaged=bytearray(original.read_bytes()); pos=int(packets[-1]["pos"])
    track_width=9-damaged[pos].bit_length(); damaged[pos+track_width+2]|=0x10
    refusals={}
    invalid=[("unknown",b"not media"),("short_ebml",b"\x1aE\xdf\xa3\x00"),
             ("short_wav",b"RIFF\xff\xff\xff\xffWAVE"),("late_matroska",bytes(damaged))]
    if a.codecs:
        coded=a.work/"avc-baseline-flac.mkv"
        invalid.extend((("overlong_avc_nal",corrupt_codec_packet(stock,coded,"v")),
                        ("bad_flac_sync",corrupt_codec_packet(stock,coded,"a")),
                        ("changed_inband_sps",corrupt_codec_packet(stock,coded,"v",changed_sps=True))))
        for path in additional:
            for pipe in (False,True):
                match(a.app,stock,["-show_entries","stream=index,codec_name,profile,level,mime_codec_string,has_b_frames,bits_per_sample,bits_per_raw_sample,nal_length_size,is_avc,avg_frame_rate,r_frame_rate"],path,pipe)
    for name,data in invalid:
        path=a.work/(name+".bin"); path.write_bytes(data)
        r=run(a.app,["-show_packets","-show_streams","-show_format"],path)
        if r.returncode==0 or json.loads(r.stdout)!={}: raise AssertionError((name,r.returncode,r.stdout[:200]))
        if name=="late_matroska" and b": packet" not in r.stderr: raise AssertionError(r.stderr)
        refusals[name]=True
    report={"stock":subprocess.check_output([stock,"-version"],text=True).splitlines()[0],
            "cases":summary,"matching_projections":len(projections)*2*len(cases),
            "projections":[x[0] for x in projections],"refusals":refusals}
    if a.codecs:
        report["codec_field_projections"]=2*len(additional)
    if a.writers:
        report["repeated_entry_comparisons"]=repeated_entries(a.app,stock,multiple)
        report["text_writers"]=text_writers(a.app,stock,[multiple,a.work/"pcm_alaw.wav",cases[2],shaped,odd])
    if a.hierarchy:
        writers=("flat","flat=h=0","flat=s=@","ini","ini=h=0")
        keyed=a.work/"hierarchy-keys.mkv"
        subprocess.run([ffmpeg,"-v","error","-y","-i",original,"-map","0","-c","copy",
                        "-metadata","a-b.é=" +metadata,"-metadata","a:b #x=" +metadata,keyed],check=True)
        key_matches=0
        for writer in writers:
            for pipe in (False,True):
                opts=["-show_entries","format_tags"]
                left,right=[run(exe,opts,keyed,pipe,writer) for exe in (a.app,stock)]
                if left.returncode or right.returncode or left.stdout!=right.stdout:
                    raise AssertionError((keyed.name,writer,pipe,left.stdout,right.stdout))
                key_matches+=1
        report["hierarchical_key_matches"]=key_matches
        report["hierarchical_writers"]=text_writers(a.app,stock,[multiple,a.work/"pcm_alaw.wav",cases[2],shaped,odd],writers)
        report["hierarchical_sections"]=check_sections(run,a.app,stock,ffmpeg,a.work,original,base,writers)
    if a.sections:
        report["sections"]=check_sections(run,a.app,stock,ffmpeg,a.work,original,base)
    if a.aiff:
        from aiff_check import check_aiff
        report["aiff"]=check_aiff(run,a.app,stock,ffmpeg,a.work,a.aiff_writer)
    text=json.dumps(report,indent=2)+"\n"
    if a.report: a.report.write_text(text)
    print(text,end="")


if __name__ == "__main__": main()
