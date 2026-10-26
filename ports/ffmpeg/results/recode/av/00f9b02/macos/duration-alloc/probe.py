"""Relink the archived diagnostic clients with a DURATION-only refusal.

Run with RELEASE INPUT WORK [--report result.json]. RELEASE is the exact
00f9b02 source archive and both build-journal.json files in their original
build environment. INPUT is duration.py's global-input.mkv.
"""
import argparse
from collections import Counter
import errno
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys

REVISION = "00f9b0215ad8bffc90def27bb54fe9c3012fb82f"
NAMES = ("control", "global", "video", "audio")
SENTINEL = b"existing named output\x00\xff\n"


def relink(release, arm, work):
    journal = json.loads((release / arm / "build-journal.json").read_text())
    source = release / "ports/ffmpeg/recode/parallel.c"
    link, = (row for row in journal["children"] if str(source) in row["argv"])
    argv = link["argv"].copy()
    wrapper = work / "parallel_with_probe.c"
    wrapper.write_text("#define av_dict_set vive_test_dict_set\n#include " + json.dumps(str(source)) + "\n")
    i = argv.index(str(source))
    argv[i:i+1] = [str(wrapper), str(Path(__file__).with_name("dict_set.c").resolve())]
    exe = work / ("vive-ffmpeg-" + arm)
    argv[argv.index("-o") + 1] = str(exe)
    subprocess.run(argv, cwd=link["cwd"], check=True)
    return exe


def observe(exe, source, work, ordinal, values, ffprobe):
    from recode.av.check import command
    from recode.parallel_check import TRACE, environment
    from recode.parallel_trace import check_workers

    dest = work / f"{exe.name}-{NAMES[ordinal]}.mkv"
    dest.write_bytes(SENTINEL)
    env = environment({**TRACE, "VIVE_TEST_DURATION_COPY": str(ordinal),
                       "ASAN_OPTIONS": "halt_on_error=1", "UBSAN_OPTIONS": "halt_on_error=1",
                       "LC_ALL": "C"})
    r = subprocess.run(command(exe, source, dest), capture_output=True, env=env, timeout=20)
    log = r.stderr.decode()
    dest.with_suffix(".log").write_text(log)
    assert not r.stdout and r.returncode == bool(ordinal), (dest, r.returncode, log)
    assert not any(s in log for s in ("Sanitizer", "runtime error:", " dirty ")), log
    calls = [(int(n), value, int(rc)) for n, value, rc in
             re.findall(r"^DURATION_COPY (\d+) (\S+) (-?\d+)$", log, re.M)]
    expected = [(n, value, -errno.ENOMEM if n == ordinal else 0)
                for n, value in enumerate(values[:ordinal or 3], 1)]
    assert calls == expected, calls

    live, released = set(), Counter()
    for op, kind, handle in re.findall(r"^VIVE_(?:ENCODE|TRANSCODE) (acquire|release) (\w+) (\w+) ", log, re.M):
        key = kind, handle
        if op == "acquire":
            assert key not in live, key
            live.add(key)
        else:
            live.remove(key)
            released[kind] += 1
    assert not live and all(released[k] for k in ("input", "output", "decoder", "encoder", "frame", "packet"))
    roles = {"decode": {}, "encode": {}}
    for op, role, tid, ok in re.findall(r"^VIVE_PARALLEL worker (\w+) (\w+) (\d+) (\d+)$", log, re.M):
        assert op not in roles[role]
        roles[role][op] = (int(tid), int(ok))
    status = check_workers(roles, not ordinal)
    assert all(ok == (not ordinal) for ok in status.values()), status
    phases = re.findall(r"^VIVE_ENCODE phase (\w+) ", log, re.M)
    writes = len(re.findall(r"^VIVE_AV_MUX ", log, re.M))
    cancelled = log.count("VIVE_PARALLEL queue cancel ")
    preserved = dest.read_bytes() == SENTINEL
    error = "write Matroska header: " + os.strerror(errno.ENOMEM)
    streams = []
    if ordinal:
        assert error in log and preserved and cancelled == 1 and not phases and not writes, log
        assert "VIVE_RECODE_PACKET read " not in log and "VIVE_ENCODE write " not in log
    else:
        assert not preserved and not cancelled and phases == ["header", "trailer"] and writes == 9
        probe = subprocess.check_output([ffprobe, "-v", "error", "-count_packets", "-show_entries",
                                         "stream=codec_name,nb_read_packets", "-of", "json", dest])
        streams = [(s["codec_name"], int(s["nb_read_packets"])) for s in json.loads(probe)["streams"]]
        assert streams == [("mpeg4", 4), ("pcm_s16le", 5)], streams
    return dict(exit=r.returncode, copies=calls, header_error=error if ordinal else None,
                sentinel_preserved=preserved, phases=phases, mux_packets=writes, reopened_streams=streams,
                cancellations=cancelled, worker_exit=status,
                decoder_joined=True, acquired_and_released=dict(sorted(released.items())))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("release", "input", "work"):
        ap.add_argument(name, type=Path)
    ap.add_argument("--report", type=Path)
    a = ap.parse_args()
    release, source, work = (p.resolve() for p in (a.release, a.input, a.work))
    work.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(release / "ports/ffmpeg"))
    link = json.loads((release / "diagnostic/build-journal.json").read_text())["children"][-1]
    ffprobe = Path(link["cwd"]).parent / "stock/ffprobe"
    tagargs = ["-v", "error", "-show_entries", "format_tags=DURATION:stream_tags=DURATION", "-of", "json"]
    tags = json.loads(subprocess.check_output([ffprobe, *tagargs, source]))
    values = [part["tags"]["DURATION"] for part in (tags["format"], *tags["streams"])]
    assert len(values) == len(set(values)) == 3, values
    result = {"source_commit": REVISION, "platform": platform.platform(), "fixture": source.name,
              "tags_in_copy_order": dict(zip(NAMES[1:], values)), "arms": {}}
    for arm in ("diagnostic", "diagnostic-sanitized"):
        exe = relink(release, arm, work)
        result["arms"][arm] = {name: observe(exe, source, work, n, values, ffprobe)
                               for n, name in enumerate(NAMES)}
    text = json.dumps(result, indent=2) + "\n"
    if a.report:
        a.report.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
