# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the checked worker projection on ordinary session clients."""
from pathlib import Path
import argparse
import subprocess

from replay import CHANNEL, CORE, HERE, SESSION, emit, model_scripts


def variants(pipeline):
    same_type = pipeline.replace("record BitTag\n", "").replace("BitTag", "NumberTag")
    yield "paired", same_type
    yield "self", same_type.replace("requester wt br ", "requester wt wr ").replace(
        "| server bt wr ", "| server bt br "
    )
    yield "spin", pipeline.replace(
        "  buffer.take data value else empty\n",
        "  buffer.take data value else empty\n  eq value 0 -> spin consume\nspin:\n  jump spin\nconsume:\n",
    )
    requester, server = pipeline.split("private proc server")
    alternate = """  eq a 0 -> alternate_read step1
alternate_read:
  call receive_one<NumberTag,SessionEnd> rx1 rx2 b else alternate_read
alternate_send:
  call session_send<BitTag,word,BitTail> tx first wait tx1 else alternate_send
  jump step3
"""
    yield "choice", requester + "private proc server" + server.replace("step1:\n", alternate + "step1:\n", 1)


def run(out):
    out.mkdir(parents=True, exist_ok=True)
    for name, scripts in model_scripts().items():
        emit(name, scripts, out)
    checks = {
        "pipeline": ("0/1, 1/0", "certificate true"),
        "cycle": ("0/1, 1/0", "no completing order"),
        "paired": ("0/1, 1/0", "certificate true"),
        "self": ("0/0, 1/1", "no completing order"),
        "spin": (None, 2),
        "choice": (None, 1),
    }
    native = CORE / ".lake/build/bin/nativeC"
    for name, source in variants((out / "pipeline.vive").read_text()):
        path = out / f"{name}.vive"
        path.write_text(source)
        with (out / f"{name}.c").open("w") as product:
            subprocess.run([native, "export", path, "net", "vive_net", "--trust-foreign-module", CHANNEL],
                           check=True, stdout=product)
    for name, (ports, expected) in checks.items():
        row = subprocess.check_output(
            ["lake", "env", "lean", "--run", HERE / "WireTrace.lean", CHANNEL, SESSION, out / f"{name}.vive"],
            cwd=CORE, text=True,
        )
        print(row, end="")
        if ports is None:
            assert row.count(" inconclusive\n") == expected and "channels " not in row, row
        else:
            assert f"channels {ports}\n" in row and row.rstrip().endswith(expected), row


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    run(cli.parse_args().output.resolve())
