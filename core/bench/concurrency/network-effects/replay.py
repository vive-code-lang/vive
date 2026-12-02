# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the two finite network examples with the stock Vive Wire and pthread providers."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
CHANNEL = CORE / "std" / "owned_channel.vive"
SESSION = CORE / "std" / "buffer_session.vive"
ROLES = ("requester", "server")
TAGS = ("NumberTag", "BitTag")
PLANS = ("Numbers", "Bits")
TAILS = ("NumberTail", "BitTail")
WRAPPED = (
    "vv_owned_channel_new", "vv_owned_channel_send", "vv_owned_channel_receive",
    "vv_owned_channel_end_send", "vv_owned_channel_end_receive", "pthread_cond_wait",
)


def worker(role, actions):
    outgoing, incoming = role, 1 - role
    body = [
        f"private proc {ROLES[role]} in tx:SessionSender<{PLANS[outgoing]}> "
        f"rx:SessionReceiver<{PLANS[incoming]}> first:SessionMessage<{TAGS[outgoing]},word> "
        f"second:SessionMessage<{TAGS[outgoing]},word> a?:word b?:word ok a b err a b",
        f"  locals tx1:SessionSender<{TAILS[outgoing]}> tx2:SessionSender<SessionEnd> "
        f"rx1:SessionReceiver<{TAILS[incoming]}> rx2:SessionReceiver<SessionEnd> wait:word",
        "  set wait 1",
    ]
    sends = receives = 0
    for step, (op, channel, *_) in enumerate(actions):
        tag = TAGS[channel]
        label = f"step{step}"
        if op == "send":
            assert channel == outgoing
            old, new, tail, value = (
                ("tx", "tx1", TAILS[channel], "first"), ("tx1", "tx2", "SessionEnd", "second")
            )[sends]
            call = f"session_send<{tag},word,{tail}> {old} {value} wait {new}"
            sends += 1
        else:
            assert op == "recv" and channel == incoming
            old, new, tail, value = (
                ("rx", "rx1", TAILS[channel], "a"), ("rx1", "rx2", "SessionEnd", "b")
            )[receives]
            call = f"receive_one<{tag},{tail}> {old} {new} {value}"
            receives += 1
        body.extend((label + ":", f"  call {call} else {label}"))
    assert sends == receives == 2
    body.extend((
        "close_tx:", "  call session_finish_sender tx2 else close_tx",
        "close_rx:", "  call session_finish_receiver rx2 else close_rx",
        "  return ok", "end",
    ))
    return "\n".join(body)


def model_scripts():
    cases = {name: [[], []] for name in ("pipeline", "cycle")}
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "Cases.lean"], cwd=CORE, text=True,
    )
    for row in output.splitlines():
        name, role, *args = row.split()
        if role == "schedule":
            assert (args == ["none"]) == (name == "cycle")
        else:
            op, channel, *payload = args
            cases[name][int(role)].append((op, int(channel), *payload))
    return cases


def check(case, actions, out):
    template = (HERE / "client.vive.in").read_text()
    bodies = "\n\n".join(worker(i, steps) for i, steps in enumerate(actions))
    text = template.replace("@SESSION@", os.path.relpath(SESSION, out)).replace("@WORKERS@", bodies)
    source = out / f"{case}.vive"
    source.write_text(text)
    bin_dir = CORE / ".lake/build/bin"
    # The unannotated cycle still runs below as a native blocking witness.
    # Certification must tell the two networks apart without executing either.
    annotated = out / f"{case}-checked.vive"
    annotated.write_text(text.replace("proc net in", "proc net deadlock_free in"))
    checked = subprocess.run([bin_dir / "vive", "check", annotated], capture_output=True, text=True)
    proof = json.loads(subprocess.check_output([bin_dir / "vive", "coverage", source, "net", "--waits"]))
    if case == "cycle":
        assert proof["status"] == "unsupported" and "circular wait" in proof["firstUnsupported"]["reason"], proof
        assert checked.returncode == 1 and "circular wait" in checked.stderr, checked
    else:
        assert proof["status"] == "proved", proof
        assert checked.returncode == 0, checked
    if case == "pipeline":
        wrong_tag = text.replace("call session_send<NumberTag,word,NumberTail>", "call session_send<BitTag,word,NumberTail>", 1)
        wrong_message = text.replace("br word0 word1 x y | server bt wr reply0 reply1", "br word0 reply1 x y | server bt wr reply0 word1", 1)
        for name, invalid, kind in [("wrong-tag", wrong_tag, "WireSender"), ("wrong-message", wrong_message, "SessionMessage")]:
            wrong = out / f"{name}.vive"
            wrong.write_text(invalid)
            rejected = subprocess.run([bin_dir / "vive", "check", wrong], capture_output=True, text=True)
            diagnostic = rejected.stdout + rejected.stderr
            assert rejected.returncode and all(word in diagnostic for word in (kind, "NumberTag", "BitTag")), diagnostic
            (out / f"{name}.txt").write_text(diagnostic)
    return source


def emit(case, actions, out):
    source = check(case, actions, out)
    bin_dir = CORE / ".lake/build/bin"
    c = out / f"{case}.c"
    with c.open("w") as result:
        subprocess.run(
            [bin_dir / "nativeC", "export", source, "net", "vive_net", "--trust-foreign-module", CHANNEL],
            check=True, stdout=result,
        )
    return c


def inputs():
    top = 2**64 - 1
    words = [
        (0, 0), (top, top), (0, top), (top, 0), (2**63, 2**63 - 1),
        (0x12345678ABCDEF00, 9030456489389440),
    ]
    bits = [(0, 0), (0, top), (top, 0), (top, top)]
    yield (11, 12, 1, 0)
    for numbers, replies in itertools.product(words, bits):
        yield (*numbers, *replies)


def run(out, cc, sanitize):
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    failures = []
    flags = ["-O2"]
    if sanitize:
        flags = ["-O1", "-g", "-no-pie", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    for case, actions in model_scripts().items():
        source = emit(case, actions, out)
        binary = out / f"{case}-native"
        subprocess.run([
            cc, "-std=c11", "-pthread", *flags, "-I", CORE / "runtime", f"-DCYCLE={int(case == 'cycle')}",
            f'-DNET_SOURCE="{source}"', CORE / "runtime/owned_channel.c", HERE / "observer.c",
            *(f"-Wl,--wrap={symbol}" for symbol in WRAPPED), "-o", binary,
        ], check=True)
        for arguments in inputs():
            # The watchdog is a harness failure. Only the observed second sends establish a cycle.
            observed = subprocess.run(
                [binary, *map(str, arguments)], capture_output=True, text=True, check=True, timeout=10,
                env={**os.environ, "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1", "UBSAN_OPTIONS": "halt_on_error=1"},
            )
            assert not observed.stderr, observed.stderr
            assert observed.stdout.startswith(case + " "), observed.stdout
            rows.append({"case": case, "inputs": arguments, "observation": observed.stdout.strip()})
        setup = out / f"{case}-setup"
        subprocess.run([
            cc, "-std=c11", "-pthread", *flags, "-I", CORE / "runtime", f'-DNET_SOURCE="{source}"',
            HERE / "setup.c", CORE / "runtime/owned_channel.c", "-Wl,--wrap=pthread_create",
            "-Wl,--wrap=vv_owned_channel_new,--wrap=vv_owned_channel_end_send,--wrap=vv_owned_channel_end_receive",
            "-o", setup,
        ], check=True)
        for stage in range(1, 8):
            recorded = subprocess.run([setup, str(stage)], capture_output=True, text=True, check=True, timeout=10)
            assert not recorded.stderr, recorded.stderr
            failures.append({"case": case, "stage": stage, "observation": recorded.stdout.strip()})
    (out / "setup.json").write_text(json.dumps(failures, indent=2) + "\n")
    (out / "observations.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} communication observations and {len(failures)} setup refusals under {cc}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, nargs="?")
    parser.add_argument("--proof-only", action="store_true", help="check both networks without the Linux native observer")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    if args.proof_only:
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            for name, actions in model_scripts().items():
                check(name, actions, Path(tmp).resolve())
        print("Core admission and instruction-level replay accept the two-channel pipeline and reject the cycle")
    elif args.out is None:
        parser.error("pass an output directory for the native run or use --proof-only")
    else:
        run(args.out.resolve(), args.cc, args.sanitize)
