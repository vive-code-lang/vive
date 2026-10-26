"""Compare a checked packet probe with pinned stock ffprobe and raw decoders."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import struct
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from recode.av.check import CASES, make_input
from remux.check import dump_bytes, good, probe, same
from recode.av.duration import info as segment_info

NO_TIME = 1 << 63
ABSENT = (1 << 64) - 1


def run_probe(app, path, via_pipe=False):
    result = good([app, "-" if via_pipe else path], data=path.read_bytes() if via_pipe else None)
    rows = [line.split() for line in result.stdout.decode().splitlines()]
    return {name: [list(map(int, row[1:])) for row in rows if row[0] == name]
            for name in ("header", "selected", "track", "packet")}


def compare(app, ffmpeg, path, decode=True):
    src = path.read_bytes()
    out = run_probe(app, path)
    same("pipe includes all physical records", run_probe(app, path, True), out)
    ref = probe(ffmpeg.with_name("ffprobe"), path, nofill=True)
    segment_end, _, _, scale, _, width, bits = out["header"][0]
    duration = struct.unpack({4:">f",8:">d"}[width],bits.to_bytes(width,"big"))[0] if width else None
    same("physical Info scale and duration", {"tick_ns":scale, "duration_ticks":duration},segment_info(path))
    same("segment end", segment_end, len(src))
    numbers = [r[1] for r in out["track"]]
    same("track count", len(numbers), len(ref["streams"]))
    video, audio = out["selected"][0]
    for row, stream in zip(out["track"], ref["streams"]):
        _, _, kind, a, b, extra, size, _ = row
        same("codec", ("mpeg4", "pcm_s16le")[kind-1], stream["codec_name"])
        same("time base", Fraction(scale, 1000000000), Fraction(stream["time_base"]))
        fields = ("width", "height") if kind == 1 else ("sample_rate", "channels")
        same("track parameters", [a,b], [int(stream[k]) for k in fields])
        same("private codec bytes", src[extra:extra+size], dump_bytes(stream.get("extradata","")))
    packet_flags = json.loads(good([ffmpeg.with_name("ffprobe"), "-v", "error", "-fflags", "+noparse+nofillin",
                                    "-show_entries", "packet=stream_index,pts,flags,pos", "-of", "json", path]).stdout)["packets"]
    same("physical/demux packet count",len(packet_flags),len(ref["packets"]))
    selected = [(p, flags) for p, flags in zip(ref["packets"], packet_flags)
                if numbers[p["stream_index"]] in (video, audio)]
    same("packet count", len(out["packet"]), len(selected))
    payloads = {video: [], audio: []}
    for row, (pkt, physical) in zip(out["packet"], selected):
        _, _, _, track, pts, key, block, at, size, _ = row
        same("stream, stored PTS, key and block offset", (track, pts, key, block),
             (numbers[pkt["stream_index"]], pkt.get("pts", NO_TIME), int("K" in physical["flags"]), int(pkt["pos"])))
        chunk = src[at:at+size]
        same("borrowed packet payload", chunk, pkt["data"])
        payloads[track].append(chunk)
    counts = {"tracks": numbers, "selected": [video, audio], "packets": len(selected),
              "payload_bytes": sum(len(p["data"]) for p, _ in selected), "scale_ns": scale,
              "physical_duration_ticks":duration}
    differences = sum(p["flags"] != raw["flags"] for p,raw in selected)
    counts["stock_parser_key_flag_changes"] = differences
    if decode:
        same("ordinary stock key flags on complete fixtures",differences,0)
        v = next(t for t in out["track"] if t[1] == video)
        elementary = src[v[5]:v[5]+v[6]] + b"".join(payloads[video])
        decode_args = ["-threads:v", "1", "-map", "0:v:0", "-fps_mode", "passthrough",
                       "-pix_fmt", "yuv420p", "-c:v", "rawvideo", "-threads:v", "1", "-f", "rawvideo", "-"]
        baseline = good([ffmpeg, "-v", "error", "-i", path, *decode_args]).stdout
        observed = good([ffmpeg, "-v", "error", "-f", "m4v", "-i", "-", *decode_args], data=elementary).stdout
        same("decoded raw MPEG4 access units in display order", observed, baseline)
        pcm = good([ffmpeg, "-v", "error", "-i", path, "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "-"]).stdout
        same("decoded signed little-endian PCM", b"".join(payloads[audio]), pcm)
        counts.update(display_yuv_bytes=len(baseline), pcm_bytes=len(pcm))
    return counts


def vint(num, width=None):
    width = width or next(w for w in range(1,9) if num < (1 << (7*w))-1)
    return ((1 << (7*width)) | num).to_bytes(width,"big")


def element(tag, payload, *, unknown=False):
    ident = tag.to_bytes((tag.bit_length()+7)//8,"big")
    return ident + (b"\xff" if unknown else vint(len(payload))) + payload


def uint(tag, n):
    return element(tag, n.to_bytes(max(1,(n.bit_length()+7)//8),"big"))


def tracks(v=129, a=257, rate=48000, extra=b"", audio_end=b"", codec=b"V_MPEG4/ISO/ASP"):
    video = (uint(0xd7,v)+uint(0x83,1)+element(0x86,codec)+
             element(0xe0,uint(0xb0,96)+uint(0xba,64))+extra)
    audio = (uint(0xd7,a)+uint(0x83,2)+element(0x86,b"A_PCM/INT/LIT")+
             element(0xe1,uint(0x9f,1)+uint(0x6264,16)+
                     element(0xb5,struct.pack(">f",rate)))+audio_end)
    return element(0xae,video)+element(0xae,audio)


def block(t, dt, flags, data):
    return vint(t) + struct.pack(">hB",dt,flags) + data


def cluster(children, time=200, unknown=False, before=b""):
    return element(0x1f43b675,before+uint(0xe7,time)+children,unknown=unknown)


def document(tr, clusters, scale=2000000, doctype=b"matroska", unknown=True, header_end=b"", segment_end=b"", info_end=b""):
    head = element(0x1a45dfa3,element(0x4282,doctype)+header_end)
    seg = element(0x1549a966,uint(0x2ad7b1,scale)+info_end)+element(0x1654ae6b,tr)+clusters+segment_end
    return head+element(0x18538067,seg,unknown=unknown)


def manufactured(work, original):
    # Reuse independently encoded MPEG-4 access units to keep the standalone
    # decoder's parser active for the signed Block timestamp and BlockGroup.
    ref = original
    video = next(p["data"] for p in ref["packets"] if ref["streams"][p["stream_index"]]["codec_type"]=="video")
    audio = next(p["data"] for p in ref["packets"] if ref["streams"][p["stream_index"]]["codec_type"]=="audio")
    vd = next(s for s in ref["streams"] if s["codec_type"]=="video")
    tr = tracks(extra=element(0x63a2,dump_bytes(vd["extradata"])))
    vb = block(129,-1,0,video)
    ab = block(257,0,0x80,audio)
    group = element(0xa0,uint(0x9b,3)+element(0xa1,vb))
    first = cluster(group,time=200,unknown=True)
    # An unknown Cluster ends on the next level-one element, including Tags.
    second = cluster(element(0xa3,ab),time=203)
    path = work / "unknown-cluster-blockgroup.mkv"
    path.write_bytes(document(tr, first+element(0x1254c367,b"")+second))
    return path, tr, vb, ab


def bad_cases(tr, vb, ab):
    sb = element(0xa3,ab)
    mk = lambda children: document(tr,cluster(children))
    # Last byte removed from an otherwise possible complete root/child extent.
    finite = document(tr,cluster(sb),unknown=False)
    cases = {
        "zero_vint": (b"\0","header"), "short_id": (b"\x1a\x45","header"),
        "wrong_document_type": (document(tr,cluster(sb),doctype=b"webm"),"header"),
        "unsupported_read_version": (document(tr,cluster(sb),header_end=uint(0x4285,5)),"header"),
        "noncanonical_id": (document(tr,cluster(sb),header_end=b"\x40\x01\x80"),"header"),
        "length_escapes_segment": (finite[:-1],"header"),
        "zero_timescale": (document(tr,cluster(sb),scale=0),"header"),
        "nan_duration": (document(tr,cluster(sb),info_end=element(0x4489,struct.pack(">d",float("nan")))),"header"),
        "negative_duration": (document(tr,cluster(sb),info_end=element(0x4489,struct.pack(">f",-1.0))),"header"),
        "missing_audio": (document(tr[:next(i for i in range(1,len(tr)) if tr[i]==0xae and tr[i+2:i+3]==b"\xd7")],cluster(sb)),"selection"),
        "duplicate_track_number": (document(tracks(v=2,a=2),cluster(sb)),"selection"),
        "wrong_video_codec": (document(tracks(codec=b"V_MPEG4/ISO/AVC"),cluster(sb)),"selection"),
        "fractional_sample_rate": (document(tracks(rate=48000.5),cluster(sb)),"selection"),
        "content_encoding": (document(tracks(audio_end=element(0x6d80,b"")),cluster(sb)),"selection"),
        "laced_xiph": (mk(element(0xa3,block(257,0,0x82,b"1234"))),"packet"),
        "laced_fixed": (mk(element(0xa3,block(257,0,0x84,b"1234"))),"packet"),
        "laced_ebml": (mk(element(0xa3,block(257,0,0x86,b"1234"))),"packet"),
        "undeclared_track": (mk(element(0xa3,block(3,0,0x80,b"xx"))),"packet"),
        "missing_timestamp": (document(tr,element(0x1f43b675,sb)),"packet"),
        "duplicate_timestamp": (mk(uint(0xe7,1)+sb),"packet"),
        "odd_pcm_payload": (mk(element(0xa3,block(257,0,0x80,b"x"))),"packet"),
        "double_block": (mk(element(0xa0,element(0xa1,vb)+element(0xa1,vb))),"packet"),
        "missing_block": (mk(element(0xa0,uint(0x9b,4))),"packet"),
        "unknown_block_extent": (mk(element(0xa3,ab,unknown=True)),"packet"),
        "overrun_cluster": (mk(b"\xa3\x90x"),"packet"),
        "late_bad_cluster": (document(tr,cluster(sb)+cluster(b"\xa3\x90x")),"packet"),
    }
    return cases


def reject(app, work, cases):
    groups = Counter()
    for name,(data,stage) in cases.items():
        path = work / (name+".mkv")
        path.write_bytes(data)
        r = subprocess.run([app,path],capture_output=True,timeout=10)
        assert r.returncode==1 and not r.stdout, (name,r.returncode,r.stdout)
        assert r.stderr.decode().startswith(stage+" refused with all "), (name,r.stderr)
        groups[stage] += 1
    return dict(groups)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock-build","app","work","report"):
        p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--corpus",type=Path,help="Use the three saved stock inputs from recode/av/check.py.")
    p.add_argument("--extra",nargs="*",type=Path,default=[])
    a = p.parse_args()
    a.work.mkdir(parents=True,exist_ok=True)
    ffmpeg = a.stock_build / "ffmpeg"
    cases = {}
    paths = {}
    for name, args in CASES.items():
        path = (a.corpus/(name+"-input.mkv") if a.corpus else make_input(ffmpeg,a.work,name,*args)[0])
        paths[name] = path
        cases[name] = compare(a.app,ffmpeg,path)
    for path in a.extra:
        cases[path.stem] = compare(a.app,ffmpeg,path)
    original = probe(ffmpeg.with_name("ffprobe"), paths["video_first_eof"], nofill=True)
    synthetic, tr, vb, ab = manufactured(a.work,original)
    cases["unknown_cluster_blockgroup"] = compare(a.app,ffmpeg,synthetic,decode=False)
    out = run_probe(a.app, synthetic)
    same("group duration, signed relative time, unknown cluster termination",
         [(r[3],r[4],r[5],r[9]) for r in out["packet"]],
         [(129,199,1,3),(257,203,1,ABSENT)])
    signed = a.work/"relative-invalid-and-reference.mkv"
    grp = element(0xa0,element(0xa1,vb)+element(0xfb,b"\xff")+element(0xfb,b"\x01"))
    signed.write_bytes(document(tr,cluster(grp,time=0)+cluster(element(0xa3,ab),time=3)))
    cases["negative_absolute_referenced"] = compare(a.app,ffmpeg,signed,decode=False)
    same("negative absolute time and referenced group",run_probe(a.app,signed)["packet"][0][4:6],[NO_TIME,0])
    refusals = bad_cases(tr,vb,ab)
    stages = reject(a.app,a.work,refusals)
    result = {"ffmpeg":good([ffmpeg,"-version"]).stdout.decode().splitlines()[0],"cases":cases,
              "refusals":{k:v[1] for k,v in refusals.items()},"refusal_stages":stages}
    a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(cases)} real/constructed packet comparisons and {len(refusals)} refusals passed")


if __name__ == "__main__":
    main()
