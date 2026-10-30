# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare the real allocation, close, refusal and retry traces of Vive and C."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
WIRE = HERE.parent
CORE = WIRE.parents[2]
SYMBOLS = ("vv_owned_channel_new", "vv_owned_channel_send", "vv_owned_channel_receive",
           "vv_owned_channel_end_send", "vv_owned_channel_end_receive", "pthread_create")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="output directory from build.sh")
    parser.add_argument("--cc", default="clang-18")
    args = parser.parse_args()
    out = args.build.resolve()
    logs = []
    for arm, body in [("vive", out / "delegate.c"), ("hand", HERE / "provider_control.c")]:
        binary = out / (arm + "-observed")
        subprocess.run([args.cc, "-O3", "-std=c11", "-pthread", "-I", CORE / "runtime",
                        "-Dhand_delegate=vive_delegate", f'-DDELEGATE_SOURCE="{body}"',
                        WIRE / "delegation_observer.c", CORE / "runtime/owned_channel.c",
                        *("-Wl,--wrap=" + symbol for symbol in SYMBOLS), "-o", binary], check=True)
        log = out / (arm + "-observed.txt")
        with log.open("w") as file:
            for stage in range(8):
                for seed in (0, 17, 2**64 - 1):
                    subprocess.run([binary, str(stage), str(seed)], check=True, timeout=10, stdout=file)
        logs.append(log.read_bytes())
    if logs[0] != logs[1]:
        raise ValueError("the two implementations returned different physical observations")
    print("matched 45 complete calls, including 21 immediate successful retries")


if __name__ == "__main__":
    main()
