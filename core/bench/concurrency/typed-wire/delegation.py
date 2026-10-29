# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Send a live word-channel receiver to another worker through a Wire queue."""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
WIRE = CORE / "std/owned_channel.vive"
SOURCE = HERE / "delegate_receiver.vive"
WRAPS = ("vv_owned_channel_new", "vv_owned_channel_send", "vv_owned_channel_receive",
         "vv_owned_channel_end_send", "vv_owned_channel_end_receive", "pthread_create")


def check_rejections(compiler, out):
    source = SOURCE.read_text().replace("../../../std/owned_channel.vive", os.path.relpath(WIRE, out))
    for name, before, after, diagnostic in [
        ("stale", "  parallel send_grant", "  call close_rx<Words> dataRx -> stale stale\nstale:\n  parallel send_grant",
         "'dataRx' is not definitely live"),
        ("wrong-direction", "type Courier = WireStep<Grant,WireReceiver<Words>,WireEnd>",
         "type Courier = WireStep<Grant,WireSender<Words>,WireEnd>", "'courier': expected WireSender"),
    ]:
        path = out / (name + ".vive")
        path.write_text(source.replace(before, after, 1))
        result = subprocess.run([compiler, "check", path], capture_output=True, text=True)
        message = result.stdout + result.stderr
        assert result.returncode != 0 and diagnostic in message, message
        (out / (name + ".log")).write_text(message)


def emit(source, generated):
    tools = CORE / ".lake/build/bin"
    subprocess.run([tools / "vive", "check", source], check=True)
    with generated.open("w") as product:
        subprocess.run([tools / "nativeC", "export", source, "net", "vive_delegate",
                        "--trust-foreign-module", WIRE], stdout=product, check=True)


def observe(generated, out, cc, sanitize=False):
    flags = (["-O1", "-g", "-no-pie", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
              "-fno-sanitize-recover=all"] if sanitize else ["-O2"])
    binary = out / "delegate"
    subprocess.run([cc, "-std=c11", "-pthread", *flags, "-I", CORE / "runtime",
                    f'-DDELEGATE_SOURCE="{generated}"', HERE / "delegation_observer.c", CORE / "runtime/owned_channel.c",
                    *("-Wl,--wrap=" + symbol for symbol in WRAPS), "-o", binary], check=True)
    env = {**os.environ, "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1", "UBSAN_OPTIONS": "halt_on_error=1"}
    with (out / "observations.log").open("w") as log:
        for stage in range(8):
            for seed in (0, 17, 2**64 - 1):
                subprocess.run([binary, str(stage), str(seed)], stdout=log, check=True, timeout=10, env=env)
    print(f"24 histories, including 21 immediate retries, under {cc}. Output in {out / 'observations.log'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    generated = out / "delegate.c"
    emit(SOURCE, generated)
    check_rejections(CORE / ".lake/build/bin/vive", out)
    observe(generated, out, args.cc, args.sanitize)


if __name__ == "__main__":
    main()
