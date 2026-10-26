"""Audit pinned Mac AV fault journals, the muxed packets and the complete stock controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from zlib import crc32

PORT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(PORT))
from remux.check import dump_bytes, timeline

REV = "b9d23b1eea1487a30895d9713829ff247cdb302d"
CASES = ("audio_first_eof", "video_first_eof", "offset_audio")
PROFILES = ("diagnostic", "diagnostic-sanitized")
MODES = ("normal", "nofillin")
OWNERS = Counter(input=1, decoder=1, encoder=1, output=1, frame=3, packet=3)
CLOCK = re.compile(r"\[[av]ost#0:(\d+)/[^]]+\] muxer <- pts:(-?\d+) pts_time:\S+ dts:(-?\d+) dts_time:\S+ duration:(\d+) duration_time:\S+ size:(\d+)")
CLUSTER = bytes.fromhex("1f43b675")


class Refused(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Refused(reason)


def ptr(value):
    return int(value, 16)


def commands(run, profile):
    journal = run / (profile + "-custody-journal")
    original = (journal/"commands.json").is_file()
    if original:
        record = json.loads((journal/"commands.json").read_text())
    else:
        # The portable capture keeps per-case raw stderr and moves normalized
        # command/status records into its sibling archive.
        run_root = run.parent
        need(json.loads((run_root/"qualification.json").read_text())["application"]==REV,
             "wrong portable application")
        with tarfile.open(run_root/"command-records.tar.gz") as arc:
            record = json.load(arc.extractfile(f"runtime/{profile}-custody.json"))
    need(record["exit"] == 0 and len(record["children"]) == len(CASES)*4, "custody subprocess count/exit")
    result = {}
    for job in record["children"]:
        argv = job["argv"]
        name = Path(argv[-1]).stem
        if Path(argv[0]).name == "vive-ffmpeg":
            need(Path(argv[0]).parents[1].name == (REV if original else "$APP") and Path(argv[0]).parent.name == profile,
                 "wrong candidate executable")
        else:
            need(Path(argv[0]).name == "ffmpeg" and "-debug_ts" in argv, "wrong stock command")
        need(name not in result, "duplicate capture")
        raw = (run/profile/"custody"/(name+".log")).read_bytes()
        if original:
            need(raw == (journal/job["stderr"]).read_bytes(), "trace differs from subprocess stderr")
        else:
            need(len(raw)==job["stderr_bytes"], "portable stderr length differs from journal")
        result[name] = (job["exit"], raw.decode())
    return result


def inspect(log, mode, clocks, audio_input):
    failed = mode != "complete"
    active, acquired, roles, encoder_packets = {}, Counter(), {"encode": [], "decode": []}, []
    phases, clock_rows, attempts, write_events, queue = [], [], [], [], []
    unrefs, releases, decoded, demuxed = {}, {}, {}, {}
    pending_read = cell = audio = last_video = video_shell = None
    positions = {}
    cancelled = False
    for i, line in enumerate(log.splitlines()):
        r = line.split()
        if not r:
            continue
        if "VIVE_" in line:
            need(line.startswith("VIVE_") and line.count("VIVE_") == 1, "interleaved trace")
        need(not any(s in line for s in ("ERROR: AddressSanitizer", "ERROR: LeakSanitizer", "runtime error:")), "sanitizer report")
        if r[0] in ("VIVE_ENCODE", "VIVE_TRANSCODE"):
            op, kind = r[1:3]
            if op in ("acquire", "release"):
                handle = ptr(r[3])
                if op == "acquire":
                    need(handle and handle not in active, "duplicate native owner")
                    active[handle] = (r[0],kind)
                    acquired[kind] += 1
                    if (r[0],kind) == ("VIVE_ENCODE","packet"):
                        encoder_packets.append(handle)
                else:
                    need(active.pop(handle,None) == (r[0],kind), "wrong native release")
                    releases[handle] = i
            if op == "dirty":
                raise Refused("nonempty retired owner")
            if (r[0],op,kind) == ("VIVE_TRANSCODE","read","ok"):
                need(pending_read and pending_read[0] == ptr(r[3]), "demux shell mismatch")
                _, identity = pending_read
                demuxed[identity] = int(r[4])
                pending_read = None
            if r[0] == "VIVE_ENCODE":
                if op == "phase":
                    handle = ptr(r[3])
                    need(active.get(handle)==("VIVE_ENCODE","output"), "phase on a dead muxer")
                    phases.append((kind,i,handle))
                if (op,kind) == ("receive","ok"):
                    video_shell = ptr(r[3])
                if op == "empty" and kind == "unref":
                    unrefs.setdefault(ptr(r[3]),[]).append(i)
                if (op,kind) == ("empty","write"):
                    write_events.append(("empty",ptr(r[3]),int(r[4])))
                if op == "write":
                    write_events.append((kind,ptr(r[3]),int(r[4])))
                    if kind=="error":
                        positions["write_error"] = i
                if (op,kind) == ("reject","write"):
                    write_events.append(("reject",ptr(r[3]),int(r[4])))
                if failed:
                    need(op not in ("flush","done"), "encoder flush or counts on refusal")
        elif r[:2] == ["VIVE_RECODE_PACKET","read"]:
            need(not pending_read and int(r[8]) == 0 and ptr(r[4]), "invalid demux read")
            pending_read = (ptr(r[2]), (ptr(r[3]),int(r[5]),int(r[7])))
        elif r[:2] == ["VIVE_RECODE_FRAME","decode"]:
            need(all(ptr(s) for s in r[8:14]), "missing decoded plane or backing")
            decoded[(ptr(r[2]),int(r[3]))] = i
        elif r[:2] == ["VIVE_PARALLEL","worker"]:
            op,role,tid,status=r[2:]
            roles[role].append((op,int(tid),int(status)))
        elif r[:2] in (["VIVE_PARALLEL","audio"], ["VIVE_PARALLEL","queue"]):
            kind,op=r[1:3]
            item = (ptr(r[3]),int(r[4]),int(r[5])) if kind=="audio" else (int(r[3]),ptr(r[4]),int(r[5]))
            queue.append((kind,op,item,i))
            if op == "put":
                need(cell is None and not cancelled, "put into unavailable cell")
                if kind == "audio":
                    need(demuxed.get(item)==audio_input, "put changed audio payload/selected stream")
                cell = (kind,item)
            elif op in ("get","drop"):
                need(cell == (kind,item), "removed different queued item")
                need((op=="drop") == cancelled, "item removal on wrong exit")
                cell = None
                if (kind,op)==("audio","get"):
                    need(audio is None, "overwritten acquired audio")
                    audio = item
            elif op == "full":
                need(cell is not None and not cancelled, "full without occupant")
            elif op == "cancel":
                need(not cancelled, "duplicate cancel")
                cancelled = True
                positions["cancel"] = i
            elif op == "refused":
                need(cancelled, "offer refused before cancellation")
        elif r[:2] == ["VIVE_ENCODE_TS","receive"]:
            last_video = tuple(map(int,r[2:6]))
            video_shell = None
        elif r[:2] == ["VIVE_ENCODE_TS","write"]:
            clock_rows.append(tuple(map(int,r[2:6])))
            write_events.append(("clock",))
        elif r[0] == "VIVE_AV_MUX":
            stamp=tuple(map(int,r[1:6]))
            payload=ptr(r[6])
            need(payload and len(clock_rows)==len(attempts)+1 and clock_rows[-1]==stamp[1:], "submission clock or size mismatch")
            attempts.append(stamp)
            write_events.append(("mux",))
            if stamp[0] == 1:
                need(audio == (payload,stamp[1],stamp[4]), "audio payload changed before mux")
                audio = None
            else:
                # The encoder's 1001/24000-second packet ticks become milliseconds.
                def ms(t):
                    magnitude = (abs(t)*1001 + 12)//24
                    return magnitude if t>=0 else -magnitude
                need(stamp[0]==0 and last_video and video_shell==encoder_packets[1] and
                     stamp[1:]==(*map(ms,last_video[:3]),last_video[3]), "encoded packet shell or rescaled clock")
                last_video = video_shell = None
        elif "Invalid packet stream index:" in line:
            muxer = re.fullmatch(r"\[matroska @ (0x[0-9a-f]+)\] Invalid packet stream index: 2",line)
            need(muxer and active.get(ptr(muxer[1]))==("VIVE_ENCODE","output"), "wrong invalid stream")
            write_events.append(("invalid-stream",))
    need(not active and acquired==OWNERS and audio is None and cell is None and not pending_read and not last_video,
         "native ownership balance")
    need([p[0] for p in phases]==["header","trailer"] and phases[0][2]==phases[1][2], "wrong header/trailer")
    for role, events in roles.items():
        expected = ["start","finish","join"] if role=="decode" else ["start","finish"]
        need([x[0] for x in events]==expected and len({x[1] for x in events})==1 and
             [x[2] for x in events]==[1]+[int(not failed)]*(len(events)-1), "worker exit or join")
    need(roles["decode"][0][1]!=roles["encode"][0][1] and cancelled==failed, "worker separation/cancellation")

    shell = encoder_packets[1]  # The first encoder packet is the queue's spare.
    expected_events = []
    for n in range(len(attempts)):
        rejected = mode=="write3" and n==2
        expected_events += [("clock",),("mux",)]
        if rejected:
            expected_events += [("reject",shell,3),("invalid-stream",)]
        expected_events += [("empty",shell,0),("error",shell,-22) if rejected else ("ok",shell,0)]
    need(write_events==expected_events, "write chronology, shell or result")
    result = {"mux":attempts, "owners":sum(acquired.values()), "decoder_joined":True}
    if mode=="complete":
        for stream in (0,1):
            need([c for c in attempts if c[0]==stream]==[c for c in clocks if c[0]==stream], "complete per-stream stock clocks")
    elif mode=="write3":
        need(len(attempts)==3 and attempts==clocks[:3], "third-write stock prefix")
        need(phases[0][1] < positions["write_error"] < positions["cancel"] < phases[1][1], "refusal/cancel/trailer order")
    else:
        def one(kind, op):
            matches = [(item,i) for k,o,item,i in queue if (k,o)==(kind,op)]
            need(len(matches)==1, "missing or duplicate " + op)
            return matches[0]
        sound,put = one("audio","put")
        frame,full = one("queue","full")
        _,cancel = one("queue","cancel")
        dropped,drop = one("audio","drop")
        first_pcm = next(c for c in clocks if c[0]==1)
        need((sound[1],sound[2])==(first_pcm[1],first_pcm[4]), "wrong queued PCM clock or extent")
        refused,refusal = one("queue","refused")
        need(not attempts and not any(o=="get" for _,o,_,_ in queue) and
             put < full < cancel < min(drop,refusal), "full cancellation chronology")
        need(sound==dropped and refused==frame and frame[0]==0 and decoded.get(frame[1:]) is not None and
             decoded[frame[1:]] < full, "cancelled different sound or picture")
        for handle,after in ((encoder_packets[0],drop),(frame[1],refusal)):
            calls = unrefs.get(handle,[])
            need(len(calls)==1 and after<calls[0]<releases[handle], "retained item not unreferenced exactly once")
        result["cancelled_items"]={"audio_pts":sound[1],"audio_bytes":sound[2],"refused_video_pts":frame[2]}
    return result


def read_packets(file, label, mode, args):
    if args.probe_cache:
        saved=json.loads((args.probe_cache/f"{label}-{mode}.json").read_text())
        need(file.stat().st_size==saved["bytes"], "cached file size")
        return saved["exit"],saved["observation"].get("packets",[])
    flags=[] if mode=="normal" else ["-fflags","+nofillin"]
    cmd=[args.ffprobe,"-v","error",*flags,"-show_packets","-show_data","-show_entries",
         "packet=stream_index,pts,dts,duration,size,flags,data","-of","json",file]
    p=subprocess.run(cmd,capture_output=True,timeout=15)
    return p.returncode,json.loads(p.stdout).get("packets",[])


def published(actual, stock, accepted):
    want=[]
    offsets=Counter()
    for stream,pts,_,_,size in accepted:
        in_stream=[p for p in stock if p["stream_index"]==stream]
        pkt=in_stream[offsets[stream]]
        offsets[stream]+=1
        need(pkt["pts"]==pts and int(pkt["size"])==size, "physical accepted clock or size")
        want.append(pkt)
    need(actual==want, "published packet clocks, flags or payload")
    payloads=[dump_bytes(p["data"]) for p in actual]
    return {"timeline":timeline({"packets":actual}), "payload_bytes":sum(map(len,payloads)),
            "payload_crc32":[f"{crc32(p):08x}" for p in payloads]}


def rejected_mutation(action, reason):
    try:
        action()
    except Refused as e:
        need(str(e)==reason, f"control expected {reason}, got {e}")
        return reason
    raise Refused("mutation passed: " + reason)


def mutation_checks(write, cancel, clocks, audio_index, actual, stock, accepted):
    tests={}
    def change(name, original, mode, expression, replacement, reason):
        altered,n = re.subn(expression,replacement,original,count=1,flags=re.M)
        need(n==1 and altered!=original,"mutation target missing: "+name)
        tests[name]=rejected_mutation(lambda:inspect(altered,mode,clocks,audio_index),reason)
    change("different rejected AVPacket shell",write,"write3",r"^(VIVE_ENCODE reject write) \w+ 3$",r"\1 1 3","write chronology, shell or result")
    change("incorrect native errno",write,"write3",r"^(VIVE_ENCODE write error \w+) -22$",r"\1 -5","write chronology, shell or result")
    change("third reject before first success",write,"write3",r"^(VIVE_ENCODE write ok (\w+) 0)$",r"VIVE_ENCODE reject write \2 3\n\1","write chronology, shell or result")
    change("encoder flush after refusal",write,"write3",r"^(VIVE_ENCODE write error \w+ -22)$",r"\1\nVIVE_ENCODE flush ok 1 0","encoder flush or counts on refusal")
    change("mux write after refusal",write,"write3",r"^(VIVE_ENCODE write error (\w+) -22)$",r"\1\nVIVE_ENCODE write ok \2 0","write chronology, shell or result")
    change("changed copied audio pointer",write,"write3",r"^(VIVE_AV_MUX 1 .*?) 0x[0-9a-f]+$",r"\1 0x1","audio payload changed before mux")
    false_stamp=(write.replace("VIVE_ENCODE_TS write 0 -42 42 206 0","VIVE_ENCODE_TS write 0 -83 42 206 0")
                 .replace("VIVE_AV_MUX 0 0 -42 42 206","VIVE_AV_MUX 0 0 -83 42 206")
                 .replace("VIVE_ENCODE_TS receive 0 -1 1 206 0","VIVE_ENCODE_TS receive 0 -2 1 206 0"))
    need(false_stamp!=write, "mutation video timestamp target")
    tests["changed receive and both write clocks"]=rejected_mutation(lambda:inspect(false_stamp,"write3",clocks,audio_index),"third-write stock prefix")
    change("drop a different audio payload",cancel,"cancel-full",r"^(VIVE_PARALLEL audio drop) 0x\w+ ",r"\1 0x1 ","removed different queued item")
    change("return a different blocked video frame",cancel,"cancel-full",r"^(VIVE_PARALLEL queue refused 0) 0x\w+ ",r"\1 0x1 ","cancelled different sound or picture")
    spare=re.search(r"^VIVE_ENCODE acquire packet (\w+) 0$",cancel,re.M)[1]
    change("omit queued audio unref",cancel,"cancel-full",rf"^VIVE_ENCODE empty unref {spare} 0$","","retained item not unreferenced exactly once")
    change("drop one release",cancel,"cancel-full",r"^VIVE_ENCODE release packet \w+ 0$","","native ownership balance")
    change("claim a different joined worker",cancel,"cancel-full",r"^(VIVE_PARALLEL worker join decode) \w+ 0$",r"\1 1 0","worker exit or join")
    mutated=[dict(p) for p in actual]
    mutated[0]["data"]=re.sub(r"(?<=: )[0-9a-f]",lambda m:"1" if m[0]=="0" else "0",mutated[0]["data"],count=1)
    need(mutated!=actual,"physical payload mutation target")
    tests["change one published audio nibble"]=rejected_mutation(lambda: published(mutated,stock,accepted),"published packet clocks, flags or payload")
    return tests


def compare(args):
    frozen_root=PORT/"results/recode/av/f8902c0"
    frozen=json.loads((frozen_root/"macos-stock.json").read_text())
    need(frozen==json.loads((args.stock_corpus/"report.json").read_text()), "frozen Mac stock corpus changed")
    if args.ffprobe:
        version=subprocess.check_output([args.ffprobe,"-version"],text=True).splitlines()[0]
        need("ffprobe version 8.1.1 " in version,"unmatched FFprobe")
    results={}
    controls={}
    for profile in PROFILES:
        captures=commands(args.run,profile)
        work=args.run/profile/"custody"
        results[profile]={}
        for case in CASES:
            stock_exit,raw_stock=captures[case+"-stock"]
            clocks=[tuple(map(int,m)) for m in CLOCK.findall(raw_stock)]
            need(stock_exit==0 and len(clocks)==len(frozen[case]["packets"]),"stock command and clocks")
            ref={}
            for mode,rc in (("complete",0),("write3",1),("cancel-full",1)):
                result,log=captures[f"{case}-{mode}"]
                need(result==rc, "wrong application status")
                ref[mode]=inspect(log,mode,clocks,frozen[case]["audio_input_index"])
            complete=ref["complete"]["mux"]
            attempted=ref["write3"]["mux"]
            need(attempted==complete[:3], "damaged successful command prefix")
            divergence=next((i+1 for i,(c,s) in enumerate(zip(complete,clocks)) if c!=s),None)
            files={k:work/(case+"-"+k+".mkv") for k in ("stock","complete","write3","cancel-full")}
            sizes={k:f.stat().st_size for k,f in files.items()}
            cancelled_file=files["cancel-full"].read_bytes()
            need(cancelled_file.startswith(bytes.fromhex("1a45dfa3")) and bytes.fromhex("18538067") in cancelled_file and
                 CLUSTER not in cancelled_file and CLUSTER in files["write3"].read_bytes(),"empty Matroska Cluster check")
            observation={}
            for mode,prop in (("normal","packets"),("nofillin","unfilled_packets")):
                exit_status,baseline=read_packets(args.stock_corpus/(case+"-stock.mkv"),"frozen-stock--"+case,mode,args)
                need(exit_status==0 and timeline({"packets":baseline})==frozen[case][prop], "frozen stock packet table")
                observed={}
                for kind,f in files.items():
                    s,observed[kind]=read_packets(f,f"{profile}--{case}-{kind}",mode,args)
                    need(s==(1 if kind=="cancel-full" else 0),"ffprobe status")
                need(observed["stock"]==observed["complete"]==baseline, "complete packet bytes versus frozen stock")
                need(not observed["cancel-full"],"packets on full cancellation")
                observation[mode]=published(observed["write3"],baseline,attempted[:2])
                if profile=="diagnostic" and case=="audio_first_eof" and mode=="normal":
                    controls=mutation_checks(captures[case+"-write3"][1],captures[case+"-cancel-full"][1],clocks,
                                             frozen[case]["audio_input_index"],observed["write3"],baseline,attempted[:2])
            results[profile][case]={
                "complete_packets":len(complete),"complete_first_cross_stream_submission_difference":divergence,
                "write3":{"attempts":[list(s)+[0 if i<2 else -22] for i,s in enumerate(attempted)],
                          "physical_file_bytes":sizes["write3"],"committed":observation},
                "cancel_full":{"physical_file_bytes":sizes["cancel-full"],"contains_cluster":False,
                               "ffprobe_exit":1,**ref["cancel-full"]["cancelled_items"]},
                "each_fault":{"exit":1,"native_owners_paired":10,"decoder_joined":True,"encoder_flushes":0}}
    return {"source":REV,"compiler":"07ba3363cd5da14675a82a273c0977d19c17fa09",
            "stock_ffmpeg":"239f2c733de417201d7ad3b3b8b0d9b63285b2b1","stock_controls":"f8902c094fb1878f010ca38cefe4c586c2fddf7d",
            "attempt_columns":["stream","pts","dts","duration","size_bytes","return"],
            "results":results,"mutation_controls":controls}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run",type=Path,required=True,help="root of the profile custody directories and subprocess journals")
    parser.add_argument("--stock-corpus",type=Path,required=True,help="unchanged stock fixture directory, including report.json")
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--ffprobe",type=Path,help="matching stock FFmpeg 8.1.1 ffprobe")
    group.add_argument("--probe-cache",type=Path,help="previous two-view ffprobe recordings for these exact files")
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    rendered=json.dumps(compare(args),indent=2)+"\n"
    if args.report: args.report.write_text(rendered)
    else: print(rendered,end="")
