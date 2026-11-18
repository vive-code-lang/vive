"""Compare quantization state and native AAC profile handling in two FFmpeg builds."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from upstream.api_client import build_test_client


PROFILES = (
    ("main", ("-profile:a", "0"), "Profile not supported!"),
    ("ltp", ("-profile:a", "3"), "Profile not supported!"),
    ("lc", ("-profile:a", "1"), None),
    ("mpeg2lc", ("-profile:a", "128"), None),
    ("pred-option", ("-aac_pred", "1"), "Unrecognized option 'aac_pred'"),
    ("ltp-option", ("-aac_ltp", "1"), "Unrecognized option 'aac_ltp'"),
)


def observe(build, label, out):
    out.mkdir(parents=True, exist_ok=True)
    client = build_test_client(build, Path(__file__).with_name("state.c"), out / "client")
    run = subprocess.run([client], capture_output=True)
    (out / "state.trace").write_bytes(run.stdout)
    (out / "state.log").write_bytes(run.stderr)
    run.check_returncode()
    if run.stderr.decode().splitlines()[0] != f"{label} quant-state":
        raise ValueError(f"{build} selected the wrong quant-state implementation")

    ffmpeg, probe = build / "ffmpeg", build / "ffprobe"
    help_text = subprocess.run([ffmpeg, "-hide_banner", "-h", "encoder=aac"], capture_output=True, check=True)
    help_output = help_text.stdout + help_text.stderr
    (out / "encoder-help.txt").write_bytes(help_output)
    for name in (b"-aac_pred", b"-aac_ltp"):
        if name in help_output:
            raise ValueError(f"{build} advertises {name!r}")

    samples = 5 * 1024 + 31
    pcm = b"".join(struct.pack("<h", (i * 217 % 24761) - 12380) for i in range(samples))
    cases = []
    for coder in ("fast", "twoloop"):
        for profile, flags, error in PROFILES:
            cmd = [ffmpeg, "-nostdin", "-hide_banner", "-v", "error", "-xerror", "-f", "s16le",
                   "-ar", "44100", "-ac", "1", "-i", "pipe:0", "-c:a", "aac", "-aac_coder", coder,
                   *flags, "-f", "adts", "pipe:1"]
            run = subprocess.run(cmd, input=pcm, capture_output=True)
            stem = f"{coder}-{profile}"
            (out / f"{stem}.log").write_bytes(run.stderr)
            result = dict(coder=coder, case=profile, flags=flags, status=run.returncode, bytes=len(run.stdout))
            if error:
                if run.returncode == 0 or run.stdout or error.encode() not in run.stderr:
                    raise ValueError(f"{build} {stem} expected {error!r}, got {run.returncode}: {run.stderr!r}")
            else:
                run.check_returncode()
                adts = out / f"{stem}.aac"
                adts.write_bytes(run.stdout)
                examine = subprocess.run(
                    [probe, "-v", "error", "-f", "aac", "-show_entries", "stream=profile:packet=size",
                     "-of", "json", adts], capture_output=True, check=True)
                meta = json.loads(examine.stdout)
                sizes = [int(row["size"]) for row in meta["packets"]]
                if not sizes or sum(sizes) != len(run.stdout) or meta["streams"][0]["profile"] != "LC":
                    raise ValueError(f"{build} {stem} produced unexpected ADTS: {meta}")
                result.update(packets=len(sizes), probe_status=examine.returncode)
            cases.append(result)
    return dict(client_status=0, help_status=help_text.returncode, cases=cases)


def compare(stock, vive, out):
    rows = {label: observe(build, label, out / label) for build, label in ((stock, "stock"), (vive, "checked"))}
    (out / "summary.json").write_text(json.dumps(rows, indent=2) + "\n")
    if rows["stock"] != rows["checked"]:
        raise ValueError(f"Stock and checked commands differ; see {out / 'summary.json'}")
    traces = ["state.trace", *(p.name for p in sorted((out / "stock").glob("*.aac")))]
    for name in traces:
        if (out / "stock" / name).read_bytes() != (out / "checked" / name).read_bytes():
            raise ValueError(f"Stock and checked {name} differ")
    print(f"Quant-state trace and {len(traces) - 1} ADTS streams match across {len(rows['stock']['cases'])} CLI cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("stock", "vive", "work-dir"):
        parser.add_argument(f"--{option}", type=Path, required=True)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve(), args.work_dir.resolve())
