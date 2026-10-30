"""Compare full FFmpeg decoder output for exceptional container and elementary streams."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.h264_annexb.media import paired_decode


def complete_decode(commands, work):
    logs = [tempfile.TemporaryFile(dir=work) for _ in commands]
    procs = [subprocess.Popen(command, stdout=subprocess.PIPE, stderr=log) for command,log in zip(commands,logs)]
    size = 0
    first = None
    try:
        while True:
            left,right = [p.stdout.read(1<<20) for p in procs]
            assert len(left) == len(right)
            if not left:
                break
            if first is None and left != right:
                first = size+next(i for i,(a,b) in enumerate(zip(left,right)) if a!=b)
            size += len(left)
        statuses = [p.wait(timeout=360) for p in procs]
        assert statuses[0] == statuses[1]
        return dict(bytes=size,status=statuses[0],equal_prefix=size if first is None else first)
    finally:
        for p in procs:
            if p.poll() is None:
                p.kill()
            p.wait()
        for f in logs:
            f.close()


def grade(build, previous, samples, work):
    rows = json.loads((previous/"media.json").read_text())["media"]
    sources = [row for row in rows if row["file"] == "CROP_B_4.mp4" or
               any(row[name]["status"] or not row[name]["frames"] for name in ("container_decode", "annex_decode"))]
    programs = [build/arm/"ffmpeg" for arm in ("stock", "vive")]
    def replay(row):
        original = (samples/"mpeg" if row["origin"] == "mpeg_group" else previous/"remux")/row["file"]
        raw = work/(original.stem+".vvc")
        args = ["-v", "error", "-i", original, "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "vvc_mp4toannexb",
                "-f", "vvc", "pipe:1"]
        streams = [subprocess.run([exe,*args], capture_output=True) for exe in programs]
        assert (streams[0].returncode,streams[0].stdout) == (streams[1].returncode,streams[1].stdout)
        assert len(streams[0].stdout) == row["annex_bytes"]
        raw.write_bytes(streams[0].stdout)
        result = dict(file=original.name)
        for name, path in (("container", original), ("elementary", raw)):
            opts = ["-threads", "1", "-v", "error", "-i", path, "-map", "0:v:0", "-fps_mode", "passthrough",
                    "-threads:v", "1", "-f", "rawvideo", "pipe:1"]
            commands = [[exe,*opts] for exe in programs]
            native = row["container_decode" if name=="container" else "annex_decode"]
            if native["errors"]:
                strict_commands = [[cmd[0],"-xerror","-err_detect","explode",*cmd[1:]] for cmd in commands]
                size,status = paired_decode(strict_commands,work)
                result[name] = complete_decode(commands,work)
                assert result[name]["equal_prefix"] >= size
                result[name].update(strict_bytes=size,strict_status=status)
                if result[name]["equal_prefix"] < result[name]["bytes"]:
                    repeats = []
                    for _ in range(4):
                        baseline = complete_decode([commands[0],commands[0]],work)
                        repeats.append(baseline)
                        assert baseline["equal_prefix"] >= size and baseline["bytes"] == result[name]["bytes"]
                        if baseline["equal_prefix"] < baseline["bytes"]:
                            break
                    else:
                        raise AssertionError((original,name,"stock decoder did not reproduce the variable suffix",repeats))
                    result[name]["stock_replays"] = repeats
            else:
                size,status = paired_decode(commands,work)
                result[name] = dict(bytes=size,status=status,equal_prefix=size)
        raw.unlink()
        (work/(original.stem+".json")).write_text(json.dumps(result,indent=2)+"\n")
        return result
    with ThreadPoolExecutor(2) as pool:
        return list(pool.map(replay,sources))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "media", "samples", "work"):
        p.add_argument("--"+name, type=Path, required=True)
    a = p.parse_args()
    w = a.work.resolve()
    w.mkdir(exist_ok=True,parents=True)
    result = grade(a.build.resolve(),a.media.resolve(),a.samples.resolve(),w)
    (w/"decoder-cli.json").write_text(json.dumps(result,indent=2)+"\n")
    print(len(result), "exceptional inputs", sum(r['container']['bytes'] for r in result), "container bytes",
          sum(r['elementary']['bytes'] for r in result), "elementary bytes")
