"""Check the one-owner mailbox and the isolated two-thread RecodePicture handoff."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT / "ports/ffmpeg/upstream"))
from avclient import client_link


def run(argv, *, cwd=None):
    result = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=30)
    if result.returncode:
        raise RuntimeError(f"{argv!r} exited {result.returncode}\n{result.stderr}")
    return result.stdout.strip()


def reject(vive, source, text, diagnostic):
    source.write_text(text)
    cmd = subprocess.run([vive, "check", source], text=True, capture_output=True, timeout=10)
    if cmd.returncode != 1 or diagnostic not in cmd.stderr:
        raise AssertionError((source.name, cmd.stderr, diagnostic))


def check_negative(vive, native, work):
    fixture = "import fixture.vive\nimport mailbox.vive\n"
    cases = {
        "reused_after_send": ("""proc bad in tx:TxFixture p:RecodePicture wait:word ok tx wait err tx p wait
  call send_t tx p wait ?
  call send_t tx p wait ?
  return ok
end""", "'p' is not definitely live"),
        "forgot_refused_frame": ("""proc bad in tx:TxFixture p:RecodePicture wait:word ok tx wait err tx wait
  call send_t tx p wait else refused
  return ok
refused: return err
end""", "'p' must be vacant"),
        "wrong_endpoint": ("""proc bad in rx:RxFixture ok - err -
  call close_t rx ?
  return ok
end""", "expected TxFixture, found RxFixture"),
        "dropped_pending_mailbox": ("""proc bad in q:Mailbox<RecodePicture> ok - err -
  drop q
  return ok
end""", "no implicit disposer"),
        "aliased_queue": ("""proc both in a:Mailbox<RecodePicture> b:Mailbox<RecodePicture> ok = err =
  return ok
end
proc bad in q:Mailbox<RecodePicture> ok = err =
  call both q q ?
  return ok
end""", "duplicate slot in call"),
        "wrong_disposer": ("""proc bad in p:RecodePicture ok - err -
  call enc_free_frame p ?
  return ok
end""", "expected FrameShell, found RecodePicture"),
        "foreign_frame": ("private foreign trusted nounwind proc bad c send_frame in p:RecodePicture ok - err p",
                          "foreign record outputs must be fresh, success-only records of words"),
        "aliased_fork": ("""proc work in q:Mailbox<RecodePicture> ok = err =
  return ok
end
proc bad in q:Mailbox<RecodePicture> ok = err =
  fork work work with q -> yes no
yes: return ok
no: return err
end""", "parallel workers require disjoint actual slots"),
    }
    for name, (body, why) in cases.items():
        reject(vive, work / (name + ".vive"), fixture + body + "\n", why)
    reject(vive, work / "mixed-import.vive", "import missing_library\n", "expected a standard library or a relative .vive import")
    reject(vive, work / "nonword-channel-payload.vive", """import channel
proc main in p:owner @tx ok p:owner err p:owner
  channel.send p else failed
  channel.close-tx
  return ok
failed: channel.close-tx
  return err
end
""", "'p': expected word, found owner")
    entry = work / "worker-entry.vive"
    entry.write_text(fixture + """proc bad in p:RecodePicture result?:word ok p result err p
  set result 1
  return ok
end
""")
    run([vive, "check", entry])
    rejected = subprocess.run([native, "export", entry, "bad", "vive_bad"],
                              text=True, capture_output=True, timeout=10)
    assert rejected.returncode == 1 and "concrete scalar results and scalar or borrowed inputs" in rejected.stderr
    return len(cases) + 3


def stage_module(path, base, seen):
    path = path.resolve()
    if path in seen:
        return
    seen.add(path)
    dest = base / path.relative_to(ROOT)
    dest.parent.mkdir(parents=True, exist_ok=True)
    source = path.read_text()
    dest.write_text(source)
    for line in source.splitlines():
        words = line.partition("#")[0].split()
        if len(words) == 2 and words[0] == "import" and words[1].endswith(".vive"):
            stage_module(path.parent / words[1], base, seen)


def check(bin_dir, ffmpeg, cc, sanitizer):
    vive, native = bin_dir / "vive", bin_dir / "nativeC"
    with TemporaryDirectory(prefix="vive-recode-transfer-") as scratch:
        base = Path(scratch)
        work = base / HERE.relative_to(ROOT)
        work.mkdir(parents=True)
        for name in ("mailbox.vive", "sequential.vive", "threaded.vive"):
            shutil.copyfile(HERE / name, work / name)
        fixture = work / "fixture.vive"

        # The same queue program can run under the reference interpreter with
        # two owning allocations per picture and no host symbols.
        shutil.copyfile(HERE / "model.vive", fixture)
        outcomes = [json.loads(run([vive, "run", work / "sequential.vive", "exercise", str(mode)]))
                    for mode in range(3)]
        assert outcomes == [dict(status="ok", result=n) for n in (250, 136, 136)]
        for count in range(5):
            row = json.loads(run([vive, "run", work / "sequential.vive", "exercise", "0", "--deny-allocation", str(count)]))
            assert row == {"status": "err", "result": None}, (count, row)

        # Preserve the declaring module's private authority. The only added
        # operations are these test leaves; the shipping source is never edited.
        defining_source = ROOT / "ports/ffmpeg/encode/codec.vive"
        stage_module(defining_source, base, set())
        owner = base / defining_source.relative_to(ROOT)
        with owner.open("a") as f:
            f.write("\n" + (HERE / "frame_bindings.inc").read_text())
        fixture.write_text("import ../../../encode/codec.vive\ntype Picture = RecodePicture\n")
        negatives = check_negative(vive, native, work)
        emitted = []
        for source, proc, symbol in (("sequential", "exercise", "sequential"),
                                     ("threaded", "producer", "producer"),
                                     ("threaded", "consumer", "consumer")):
            c = work / (symbol + ".c")
            c.write_text(run([native, "export", work / (source + ".vive"), proc,
                              "vive_" + symbol, "--trust-foreign-module", owner]) + "\n")
            emitted.append(c)

        link = client_link(ffmpeg)
        if cc:
            link[0] = cc
        flags = ["-std=c11", "-pthread", "-O2", "-I" + str(ffmpeg),
                 "-I" + str((ffmpeg / "src").resolve()), "-I" + str(ROOT / "core/runtime")]
        if sanitizer == "address":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        elif sanitizer == "thread":
            flags += ["-fsanitize=thread", "-fno-omit-frame-pointer"]
        exe = work / "probe"
        i = link.index("ffprobe_g")
        link[i:i+1] = [exe, *flags, *emitted, HERE / "frames.c", HERE / "handoff.c"]
        run(link, cwd=ffmpeg)
        native_rows = run([exe]).splitlines()

        # Compare the observed FIFO service with its reference execution.
        relay = ROOT / "core/examples/relay.vive"
        c = work / "relay.c"
        c.write_text(run([native, "--observe", relay]) + "\n")
        exe = work / "relay"
        run([link[0], "-std=c11", "-O2", "-pthread", "-DVIVE_OBSERVE=1",
             "-I" + str(ROOT / "core/runtime"), c, ROOT / "core/runtime/runtime.c", "-o", exe])
        reference = json.loads(run([native, "reference", relay, "--observe"]))
        assert json.loads(run([exe])) == reference
        return {"reference": outcomes, "refused_allocations": 5, "checked_rejections": negatives,
                "sanitizer": sanitizer, "fifo": reference["channel"], "native": native_rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "core/.lake/build/bin")
    parser.add_argument("--ffmpeg-build", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC"))
    parser.add_argument("--sanitizer", choices=("address", "thread", "none"), default="address")
    args = parser.parse_args()
    print(json.dumps(check(args.bin_dir.resolve(), args.ffmpeg_build.resolve(), args.cc, args.sanitizer), indent=2))
