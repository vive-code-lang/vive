"""Count instructions in the public send and receive callbacks of a qualified MPEG audio job."""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOTS = ("vive_mpa_layer_alloc", "vive_mpa_layer_scales", "vive_mpa_layer_samples")


def measure(command, region, prefix):
    profile = prefix.with_suffix(".cg")
    with prefix.with_suffix(".log").open("wb") as log:
        subprocess.run(["valgrind", "--tool=callgrind", "--collect-atstart=no",
                        "--toggle-collect=" + region,
                        "--callgrind-out-file=" + str(profile), *command],
                       stdout=subprocess.DEVNULL, stderr=log, check=True)
    flat = subprocess.check_output(["callgrind_annotate", "--inclusive=no", "--threshold=99.99",
                                    "--auto=no", "--show-percs=no", profile], text=True)
    prefix.with_suffix(".flat").write_text(flat)
    total = next(int(line.split()[0].replace(",", "")) for line in flat.splitlines()
                 if line.endswith("PROGRAM TOTALS"))
    costs = {}
    for line in flat.splitlines():
        for name in ROOTS:
            if ":" + name + " " in line:
                costs[name] = int(line.split()[0].replace(",", ""))
    return {"guest_instructions": total, "checked_root_self_instructions": costs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="report.json from a run with --artifacts")
    parser.add_argument("--job", default="git-iso-layer1-mp1float-avcodec")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    report = json.loads(args.report.read_text())
    job = next(j for j in report["jobs"] if j["name"] == args.job)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    args.out.mkdir(parents=True, exist_ok=True)
    result = {"job": job["name"], "stream_copies": job["units"],
              "complete_pcm_bytes": job["qualification_bytes"], "regions": {}}
    for region in ("avcodec_send_packet", "avcodec_receive_frame"):
        result["regions"][region] = {}
        for arm, command in job["commands"].items():
            command = [str(arg).replace("$RUN", str(args.report.resolve().parent)) for arg in command]
            prefix = args.out / (region + "-" + arm)
            result["regions"][region][arm] = measure(command, region, prefix)
    output = json.dumps(result, indent=2) + "\n"
    (args.out / "report.json").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
