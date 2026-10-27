"""Run the upstream VP8 IVF FATE vectors and exercise public format defaults."""
import argparse
import json
from pathlib import Path
import subprocess

from ivf_check import run

VECTORS = "8afcf0579a9d5221ff892dd197af21ac3d56962d"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--checked", type=Path, required=True)
    cli.add_argument("--fate-suite", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    cli.add_argument("--results", type=Path, required=True)
    a = cli.parse_args()
    builds = [p.resolve() for p in (a.stock, a.checked)]
    suite = a.fate_suite.resolve()
    a.work.mkdir(parents=True, exist_ok=True)
    report = {"ffmpeg_revision": FFMPEG, "webm_vectors_revision": VECTORS,
              "registered_revision": "7414f2b385e9e2dc1335221fee3491dce62a44b0",
              "fate": {}, "missing_optional_fixtures": []}
    names = [f"vp8-test-vector-{i:03}" for i in range(1, 18)]
    # The two other direct IVF VP8/VP9 decode targets use FFmpeg-specific inputs.
    for name, sample in (("vp8-sign-bias", "vp8/sintel-signbias.ivf"),
                         ("vp9-05-resize", "vp9-test-vectors/vp90-2-05-resize.ivf")):
        if (suite / sample).is_file():
            names.append(name)
        else:
            report["missing_optional_fixtures"].append(sample)
    for b in builds:
        p = subprocess.run(["make", "-j2", "SAMPLES=" + str(suite), *("fate-" + n for n in names)],
                           cwd=b, capture_output=True)
        assert p.returncode == 0, (p.stdout[-4096:], p.stderr[-4096:])
    for n in names:
        rows = [(b / "tests/data/fate" / (n + ".rep")).read_text().strip() for b in builds]
        assert rows[0] == rows[1] == n + ":0::", (n, rows)
        ref = a.stock.parent / "src-stock/tests/ref/fate" / n
        report["fate"][n] = sum(line.startswith("0,") for line in ref.read_text().splitlines())

    def pair(binary, args):
        results = [run([b / binary, *args]) for b in builds]
        assert all(r.returncode == 0 for r in results) and results[0].stdout == results[1].stdout
        return results[0].stdout

    report["registry"] = {}
    for role in ("demuxer", "muxer"):
        output = pair("ffmpeg", ["-hide_banner", "-h", role + "=ivf"]).decode()
        assert "On2 IVF" in output
        if role == "muxer":
            assert "Default video codec: vp8." in output
        report["registry"][role] = output.strip().splitlines()

    source = suite / "vp8-test-vectors-r1/vp80-00-comprehensive-001.ivf"
    report["seek"] = []
    for interval in ("0%+#3", "0.85%+#3,0.10%+#2", "0.40%+#4"):
        data = pair("ffprobe", ["-v", "error", "-read_intervals", interval, "-show_packets",
                                "-show_entries", "packet=pts,pos,size,flags", "-of", "json", source])
        packets = json.loads(data)["packets"]
        assert len(packets) >= 3
        report["seek"].append({"interval": interval, "packets": packets})
    auto_files = []
    for i, b in enumerate(builds):
        out = a.work / f"default-{i}.ivf"
        p = run([b / "ffmpeg", "-v", "error", "-i", source, "-map", "0:v", "-c", "copy", "-y", out])
        assert p.returncode == 0, p.stderr
        auto_files.append(out.read_bytes())
    assert auto_files[0] == auto_files[1]
    report["automatic_input_and_output"] = {"bytes": len(auto_files[0]), "packets": int.from_bytes(auto_files[0][24:28], "little")}
    a.results.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(names)} original upstream IVF FATE cases, {sum(report['fate'].values())} visible frames")


if __name__ == "__main__":
    main()
