# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise the two-channel admission rule on real, well-typed worker captures."""
import argparse
from pathlib import Path
import subprocess

from replay import CHANNEL, CORE, HERE, SESSION, emit, model_scripts


def third_receiver(pipeline, boxed):
    receiver = "SessionReceiver<Numbers>"
    field = "box" if boxed else "spare"
    ty = f"Holder<{receiver}>" if boxed else receiver
    header, server = pipeline.split("private proc server ")
    server, root = server.split("proc net ")
    server = server.replace("b?:word ok a b err a b", f"b?:word {field}:{ty} ok a b {field} err a b {field}")
    server = server.replace("NumberTail> rx rx1 a", "NumberTail> spare rx1 a")
    server = server.replace("  return ok", f"  {'pack box rx' if boxed else 'move rx spare'}\n  return ok")

    capture = "box" if boxed else "spareRx"
    locals_ = f"spareTx:SessionSender<Numbers> spareRx:{receiver} "
    pack = unpack = ""
    if boxed:
        header = header.replace("record NumberTag", "record Holder<T> item:T\nrecord NumberTag", 1)
        server = server.replace("  locals ", f"  locals spare:{receiver} ", 1)
        server = server.replace("  set wait 1", "  unpack box spare\n  set wait 1", 1)
        locals_ += f"box:{ty} "
        pack, unpack = "  pack box spareRx\n", "  unpack box spareRx\n"
    root = root.replace("  locals ", "  locals " + locals_, 1)
    root = root.replace("  call session_open<Numbers> wt wr else discard_reply1",
                        "  call session_open<Numbers> spareTx spareRx else discard_reply1\n" + pack +
                        "  call session_open<Numbers> wt wr else close_spares")
    root = root.replace("z w ->", f"z w {capture} ->")
    close = ("{begin}:\n" + (unpack + "{tx}:\n" if boxed else "") +
             "  call session_abort_sender<Numbers> spareTx else " + ("{tx}" if boxed else "{begin}") +
             "\n{rx}:\n  call session_abort_receiver<Numbers> spareRx else {rx}\n")
    root = root.replace("done:\n", close.format(begin="done", tx="done_tx", rx="done_rx"))
    root = root.replace("discard_reply1:\n", close.format(begin="close_spares", tx="spare_tx", rx="spare_rx") + "discard_reply1:\n")
    return header + "private proc server " + server + "proc net " + root


def additional_input(pipeline, ty, *, declaration="", scratch="", init=None, release="drop extra"):
    header, server = pipeline.split("private proc server ")
    server, root = server.split("proc net ")
    if declaration:
        header = header.replace("record NumberTag", declaration + "\nrecord NumberTag", 1)
    formal = f"extra:{ty} ok a b extra err a b extra" if init else f"extra?:{ty} ok a b err a b"
    server = server.replace("b?:word ok a b err a b", f"b?:word {formal}")
    root = root.replace("  locals ", f"  locals extra:{ty} {scratch}", 1)
    root = root.replace("z w ->", "z w extra ->")
    if init:
        root = root.replace("  and u bit0 1", init + "\n  and u bit0 1", 1)
        root = root.replace("first word0 ?", "first word0 else release_err", 1)
        for outcome in ("ok", "err"):
            label = "release_" + outcome
            cleanup = release.format(retry=label)
            skip = "no_extra:\n" if outcome == "err" else ""
            root = root.replace(f"  return {outcome}", f"{label}:\n  {cleanup}\n{skip}  return {outcome}", 1)
    return header + "private proc server " + server + "proc net " + root


def cases(pipeline):
    receiver = "SessionReceiver<Numbers>"
    third = third_receiver(pipeline, False)
    yield "pipeline", pipeline, "admitted"
    yield "third", third, "stalled"
    yield "boxed", third_receiver(pipeline, True), "stalled"
    yield "vacant", additional_input(pipeline, receiver), "admitted"
    yield "phantom", additional_input(pipeline, f"Stamp<{receiver}>", declaration="record Stamp<Tag> value:word",
                                      init="  set u 43\n  pack extra u"), "admitted"
    yield "words", additional_input(pipeline, "buffer<word>", init="  buffer.init extra 0 else no_extra"), "admitted"
    for store in ("buffer", "slots"):
        program = additional_input(pipeline, f"{store}<Holder<{receiver}>>", declaration="record Holder<T> item:T",
                                   init=f"  {store}.init extra 0 else no_extra",
                                   release=f"{store}.release_empty extra else {{retry}}")
        yield store, program, "outside"
    payload = f"<BitTag,{receiver}>"
    message = additional_input(pipeline, "SessionMessage" + payload, scratch=f"data:buffer<{receiver}> ",
                               init=("  buffer.init data 0 else no_extra\nseal:\n"
                                     f"  call session_message{payload} data extra else seal"),
                               release=(f"call session_payload{payload} extra data else {{retry}}\n"
                                        "{retry}_data:\n  buffer.release_empty data else {retry}_data"))
    yield "message", message, "outside"


def run(out, compilers):
    out.mkdir(parents=True, exist_ok=True)
    emit("pipeline", model_scripts()["pipeline"], out)
    samples = list(cases((out / "pipeline.vive").read_text()))
    paths = []
    for name, source, _ in samples:
        path = out / (name + ".vive")
        paths.append(path)
        path.write_text(source)
        subprocess.run([CORE / ".lake/build/bin/vive", "check", path], check=True)
        with (out / (name + ".c")).open("w") as product:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", path, "net", "vive_net",
                            "--trust-foreign-module", CHANNEL], stdout=product, check=True)
    result = subprocess.check_output(["lake", "env", "lean", "--run", HERE / "WireTrace.lean", CHANNEL,
                                      SESSION, *paths], cwd=CORE, text=True)
    for i, (_, _, result_kind) in enumerate(samples):
        section = result.split(str(paths[i]) + "\n", 1)[1]
        if i + 1 < len(paths):
            section = section.split(str(paths[i + 1]) + "\n", 1)[0]
        assert ("certificate true" in section) == (result_kind == "admitted"), section
        assert ("worker captures do not fit two channels carrying words" in section) == (result_kind != "admitted"), section
    (out / "inferred.txt").write_text(result)
    for cc in compilers:
        for name, _, result_kind in samples:
            binary = out / f"{name}-{Path(cc).name}"
            wraps = ("vv_owned_channel_new", "vv_owned_channel_send", "vv_owned_channel_receive", "pthread_cond_wait")
            subprocess.run([cc, "-std=c11", "-O2", "-pthread", "-I", CORE / "runtime", out / (name + ".c"),
                            HERE / "capture_wait.c", *("-Wl,--wrap=" + symbol for symbol in wraps), "-o", binary], check=True)
            for first in (0, 17, 2**64 - 1):
                waits = result_kind == "stalled"
                output = subprocess.check_output([binary, "wait" if waits else "return", str(first)], timeout=10, text=True)
                print(f"{name} {cc} {output}", end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", action="append")
    args = parser.parse_args()
    run(args.out.resolve(), args.cc or ["cc"])
