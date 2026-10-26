"""Exercise real QTRLE history ownership on ENOMEM and grade rejected checked transfers."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

UP = Path(__file__).resolve().parent
sys.path.insert(0, str(UP))
from build import CACHE, PIN, REPO

HISTORY = UP.parent/"qtrle_encode_history.vive"
RESULTS = UP.parent/"results/qtrle"
HISTORY_NAMES = ("qtrle_history_new", "qtrle_history_update", "qtrle_history_close")
SANITIZE = ("-O1", "-g", "-std=c11", "-fsanitize=address,undefined", "-fno-sanitize-recover=all")


def link(build, source, target, inputs, libs):
    config = dict(s.split("=",1) for s in (build/"ffbuild/config.mak").read_text().splitlines()
                  if "=" in s and not s.startswith("#"))
    flags = [os.environ.get("CC","cc"), *SANITIZE, "-I", build, "-I", build/"src",
             "-I", UP, "-I", REPO/"core/runtime", source, *inputs]
    flags += [build/("lib"+lib)/("lib"+lib+".a") for lib in libs]
    flags.append("-L"+str(build.parent/"link"))
    for lib in libs:
        flags += shlex.split(config["EXTRALIBS-"+lib])
    subprocess.run([*flags, "-o", target], check=True)


def registered(build, tmp, label, preserve):
    exe = tmp/label
    link(build, UP/"qtrle_encode_history_api.c", exe, [], ["avcodec","avutil"])
    run = subprocess.run([exe, str(int(preserve))], capture_output=True)
    assert run.returncode == 0, (label, run.stdout, run.stderr)
    message = "cannot retain QTRLE frame reference" if preserve else "cannot add reference"
    assert message.encode() in run.stderr, run.stderr
    return {**json.loads(run.stdout), "codec_diagnostic":message}


def direct(build, tmp):
    exe = tmp/"history-guard"
    # The same generated exports that were linked to the registered encoder
    # are recompiled with instrumentation for the isolated public AVFrame test.
    generated = [build.parent/"link"/(name+".c") for name in HISTORY_NAMES]
    link(build, UP/"qtrle_encode_history_guard.c", exe, generated, ["avutil"])
    return json.loads(subprocess.check_output([exe]))


def refused_source(vive, tmp):
    source = HISTORY.read_text()
    subprocess.run([vive, "check", HISTORY], check=True, stdout=subprocess.DEVNULL)
    edits = {
        "swapped_previous_and_spare": ("call qth_put vacant fresh empty ?", "call qth_put vacant empty fresh ?",
                                       "expected QtrePrevious, found QtreSpare"),
        "publish_twice": ("call qth_put vacant fresh empty ?",
                          "call qth_put vacant fresh empty ?\n  call qth_put vacant fresh empty ?",
                          "'vacant' is not definitely live"),
        "publish_failed_acquisition": ("call qth_put vacant previous empty else failed",
                                       "call qth_put vacant fresh empty else failed",
                                       "'fresh' is not definitely live"),
    }
    result = {}
    for label,(old,new,expected) in edits.items():
        assert source.count(old)==1
        path = tmp/(label+".vive")
        path.write_text(source.replace(old,new))
        run = subprocess.run([vive,"check",path],capture_output=True,text=True)
        assert run.returncode and expected in run.stderr, (label,run.stdout,run.stderr)
        result[label] = run.stderr.strip().split(": ",1)[1]
    return result


def compare_media(initial, selected):
    before = json.loads(initial.read_text())
    after = json.loads(selected.read_text())
    old, new = before["dispatch"]["imports"]["vive"], after["dispatch"]["imports"]["vive"]
    added = sorted(set(new) - set(old))
    assert added == ["vive_"+name for name in sorted(HISTORY_NAMES)]
    after["dispatch"]["imports"]["vive"] = old
    assert after == before, "a media, custody, refusal, sanitizer or FATE result changed"
    rows = after["profiles"]
    return {"profiles":len(rows), "packets":sum(r["frames"] for r in rows),
            "packet_bytes":sum(r["packet_bytes"] for r in rows),
            "decoded_bytes_across_four_reader_pairs":4*sum(r["native_bytes_per_decode"] for r in rows),
            "added_history_imports":added, "all_other_recorded_fields_equal":True}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=CACHE/"qtrle-encode-managed/stock")
    p.add_argument("--initial",type=Path,help="optional encoder built at e96e56d4 with FFmpeg-owned history")
    p.add_argument("--checked",type=Path,default=CACHE/"qtrle-encode-managed/vive")
    p.add_argument("--vive-check",type=Path,default=REPO/"core/.lake/build/bin/vive")
    p.add_argument("--initial-report",type=Path,default=RESULTS/"encode.json")
    p.add_argument("--media-report",type=Path,default=RESULTS/"encode-history-media.json")
    p.add_argument("--report",type=Path)
    args=p.parse_args()
    checked=args.checked.resolve()
    with tempfile.TemporaryDirectory() as name:
        tmp=Path(name)
        received={"stock":registered(args.stock.resolve(),tmp,"stock",False)}
        if args.initial:
            received["initial_checked_packets_native_history"]=registered(args.initial.resolve(),tmp,"initial",False)
        received["checked_history"]=registered(checked,tmp,"checked",True)
        result={"ffmpeg":PIN,"initial_application":"e96e56d4d533fa1358e98219e130b341321a490c",
                "registered_enomem":received, "direct_asan_ubsan":direct(checked,tmp),
                "rejected_source":refused_source(args.vive_check.resolve(),tmp),
                "ordinary_media":compare_media(args.initial_report,args.media_report)}
    data=json.dumps(result,indent=2)+"\n"
    if args.report:
        args.report.write_text(data)
    else:
        print(data,end="")


if __name__=="__main__":
    main()
