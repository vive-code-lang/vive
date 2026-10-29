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
        f"private proc {ROLES[role]} in tx:WireSender<{PLANS[outgoing]}> "
        f"rx:WireReceiver<{PLANS[incoming]}> first:word second:word a?:word b?:word ok a b err a b",
        f"  locals tx1:WireSender<{TAILS[outgoing]}> tx2:WireSender<WireEnd> "
        f"rx1:WireReceiver<{TAILS[incoming]}> rx2:WireReceiver<WireEnd> n:word",
    ]
    sends = receives = 0
    for step, (op, channel, *_) in enumerate(actions):
        tag = TAGS[channel]
        label = f"step{step}"
        if op == "send":
            assert channel == outgoing
            old, new, tail, value = (
                ("tx", "tx1", TAILS[channel], "first"), ("tx1", "tx2", "WireEnd", "second")
            )[sends]
            body.append(f"  set n {value}")
            call = f"send_one<{tag},{tail}> {old} n {new}"
            sends += 1
        else:
            assert op == "recv" and channel == incoming
            old, new, tail, value = (
                ("rx", "rx1", TAILS[channel], "a"), ("rx1", "rx2", "WireEnd", "b")
            )[receives]
            call = f"receive_one<{tag},{tail}> {old} {new} {value}"
            receives += 1
        body.extend((label + ":", f"  call {call} else {label}"))
    assert sends == receives == 2
    body.extend((
        "close_tx:", "  call wire_abort_sender<WireEnd> tx2 else close_tx",
        "close_rx:", "  call wire_abort_receiver<WireEnd> rx2 else close_rx",
        "  drop first", "  drop second", "  return ok", "end",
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


def emit(case, actions, out):
    template = (HERE / "client.vive.in").read_text()
    bodies = "\n\n".join(worker(i, steps) for i, steps in enumerate(actions))
    text = template.replace("@CHANNEL@", os.path.relpath(CHANNEL, out)).replace("@WORKERS@", bodies)
    source = out / f"{case}.vive"
    source.write_text(text)
    bin_dir = CORE / ".lake/build/bin"
    if case == "pipeline":
        wrong = out / "wrong-tag.vive"
        wrong.write_text(text.replace("call send_one<NumberTag,NumberTail>", "call send_one<BitTag,NumberTail>", 1))
        rejected = subprocess.run([bin_dir / "vive", "check", wrong], capture_output=True, text=True)
        diagnostic = rejected.stdout + rejected.stderr
        assert rejected.returncode and all(name in diagnostic for name in ("WireSender", "NumberTag", "BitTag"))
        (out / "wrong-tag.txt").write_text(diagnostic)
    subprocess.run([bin_dir / "vive", "check", source], check=True, stdout=subprocess.DEVNULL)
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
    flags = ["-O2"]
    if sanitize:
        flags = ["-O1", "-g", "-no-pie", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    for case, actions in model_scripts().items():
        source = emit(case, actions, out)
        binary = out / f"{case}-native"
        subprocess.run([
            cc, "-std=c11", "-pthread", *flags, "-I", CORE / "runtime", f"-DCYCLE={int(case == 'cycle')}",
            source, CORE / "runtime/owned_channel.c", HERE / "observer.c",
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
    (out / "observations.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} native observations under {cc}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    run(args.out.resolve(), args.cc, args.sanitize)
