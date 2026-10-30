# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay committed native queue events through the endpoint delegation proof."""
import argparse
import os
from pathlib import Path
import subprocess

from delegation import CORE, HERE, SOURCE, emit


def observed_provider(out):
    provider = (CORE / "runtime/owned_channel.c").read_text()
    probes = [
        ("#include <pthread.h>", "#include <pthread.h>\n"
         "extern void delegation_open(uint64_t);\n"
         "extern void delegation_turn(uint64_t, unsigned);\n"
         "extern void delegation_event(uint64_t, unsigned);"),
        ("*id = (uint64_t)(uintptr_t)q;", "*id = (uint64_t)(uintptr_t)q;\n    delegation_open(*id);"),
        ("static bool begin_send(buffer_channel *q, uint64_t wait) {",
         "static bool begin_send(buffer_channel *q, uint64_t wait) {\n    delegation_turn((uintptr_t)q, 0);"),
        ("static bool begin_receive(buffer_channel *q, uint64_t wait) {",
         "static bool begin_receive(buffer_channel *q, uint64_t wait) {\n    delegation_turn((uintptr_t)q, 2);"),
        ("q->full = full;", "q->full = full;\n    delegation_event((uintptr_t)q, full ? 0 : 2);"),
        ("static bool end_channel(uint64_t id, bool sending) {",
         "static bool end_channel(uint64_t id, bool sending) {\n    delegation_turn(id, sending ? 1 : 3);"),
        ("bool last = !q->sender && !q->receiver;",
         "bool last = !q->sender && !q->receiver;\n    delegation_event(id, sending ? 1 : 3);"),
    ]
    for source, observed in probes:
        if provider.count(source) != 1:
            raise ValueError(f"cannot place queue observer at {source!r}")
        provider = provider.replace(source, observed)
    path = out / "provider.c"
    path.write_text(provider)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(filter(None, [str(out), os.getenv("LEAN_PATH")]))}
    for name, directory in [("Queue", HERE.parent / "owned-channel"), ("Delegation", HERE)]:
        subprocess.run([args.lean, "-o", out / (name + ".olean"), name + ".lean"],
                       cwd=directory, env=env, check=True)
    replay = [args.lean, "--run", "DelegationTrace.lean"]
    model = subprocess.check_output(replay, cwd=HERE, env=env, text=True).splitlines()
    (out / "model.txt").write_text("\n".join(model) + "\n")
    generated = out / "delegate.c"
    emit(SOURCE, generated)
    binary = out / "delegate"
    subprocess.run([args.cc, "-std=c11", "-pthread", "-O2", "-I", CORE / "runtime", generated,
                    observed_provider(out), HERE / "delegation_schedule.c", "-o", binary], check=True)
    histories = []
    for index, schedule in enumerate([*model, *(["-"] * 64)]):
        seed = index * 0x9E3779B97F4A7C15 % (1 << 64)
        actual = subprocess.check_output([binary, schedule, str(seed)], timeout=10, text=True).strip()
        if schedule != "-" and schedule != actual:
            raise ValueError(f"requested {schedule}, observed {actual}")
        histories.append(actual)
    log = out / "native.txt"
    log.write_text("\n".join(histories) + "\n")
    subprocess.run([*replay, log], cwd=HERE, env=env, check=True)
    spontaneous = histories[len(model):]
    print(f"{len(model)} directed orders, {len(spontaneous)} spontaneous calls, "
          f"{len(set(spontaneous))} distinct spontaneous orders under {args.cc}")


if __name__ == "__main__":
    main()
