"""Qualify two configured FFmpeg products through their registered AAC codecs and containers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def commands(stock, checked, samples, out, link, xhe_media):
    python = sys.executable
    public = {
        "adts-header": "adts/check.py", "parser": "parser/check.py", "frame": "frame/check.py",
        "channel-headers": "ics/check.py", "latm-transport": "latm/decode/check.py",
        "fill": "extensions/check.py", "setup": "initialize/check.py",
        "prediction": "dsp/check.py", "windows": "windows/check.py",
        "math-tables": "math_tables/check.py", "complex-gains": "gain/check_complex.py",
    }
    cases = {name: [python, HERE / script, "--stock", stock, "--vive", checked, "--out", out / name]
             for name, script in public.items()}
    cases.update({
        "stock-fate": ["make", "-j", "-C", stock, "fate-aac", f"SAMPLES={samples}"],
        "fate": ["make", "-j", "-C", checked, "fate-aac", f"SAMPLES={samples}"],
        "containers": [python, HERE / "containers/check.py", stock, checked, samples],
        "encode": [python, HERE / "encoder/check.py", "--stock", stock, "--vive", checked,
                   "--report", out / "encodes.json"],
        "spectral": [python, HERE / "spectrum/tests/block.py", stock, checked],
        "encoder-spectral": [python, HERE / "encoder/spectral/check.py", "--stock", stock, "--vive", checked],
        "encoder-frame": [python, HERE / "encoder/tests/frame.py", stock, checked],
        "encoder-quant-state": [python, HERE / "encoder/quant_state/tests/check.py", "--stock", stock,
                                "--vive", checked, "--work-dir", out / "encoder-quant-state"],
        "encoder-twoloop": [python, HERE / "encoder/twoloop/tests/search.py", stock, checked],
        "layout": [python, HERE / "layout/tests/storage.py", stock, checked],
        "sbr": [python, HERE / "sbr/ps_reconstruction/check.py", stock, checked, samples],
        "sbr-syntax": [python, HERE / "sbr/tests/syntax.py", stock, checked,
                       link / "providers/aac-sbr"],
        "usac": [python, HERE / "usac/check.py", "--stock", stock, "--vive", checked,
                 "--link", link / "provider-headers", "--samples", samples / "aac/usac",
                 "--out", out / "usac"],
        "mps-entropy": [python, HERE / "usac/mps/tests/entropy.py", stock, checked],
        "mps-index": [python, HERE / "usac/mps/tests/index.py", stock, link / "providers/aac-mps"],
        "pcm": [python, HERE / "tests/pcm.py", stock, checked, samples],
    })
    for stage in ("init", "analysis", "window"):
        cases["psy-" + stage] = [python, HERE / "encoder/psy/tests" / (stage + ".py"),
                                 stock, link / "providers/aac-encoder-psy"]
    if xhe_media:
        cases["xhe"] = [python, HERE / "sbr/tests/usac_media.py", "check", stock, checked, xhe_media]
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--link", type=Path, help="installed provider directory (default: beside the checked build)")
    parser.add_argument("--out", type=Path, help="directory for logs and focused comparison outputs")
    parser.add_argument("--xhe-media", type=Path, help="directory of exhale-generated USAC/SBR inputs")
    parser.add_argument("--case", action="append", help="run a named group; repeat to combine groups")
    parser.add_argument("--list", action="store_true", help="show available groups for these products")
    args = parser.parse_args()
    if args.list:
        print("\n".join(commands(Path(), Path(), Path(), Path(), Path(), Path())))
        return 0
    if not all((args.stock, args.vive, args.samples)):
        parser.error("--stock, --vive and --samples are required to run the checks")
    checked = args.vive.resolve()
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="vive-aac-"))
    cases = commands(args.stock.resolve(), checked, args.samples.resolve(), out,
                     args.link.resolve() if args.link else checked.parent / "link",
                     args.xhe_media.resolve() if args.xhe_media else None)
    selected = dict.fromkeys(args.case or cases)
    if "xhe" in selected and not args.xhe_media:
        parser.error("--case xhe needs --xhe-media with the generated USAC/SBR inputs")
    unknown = set(selected) - cases.keys()
    if unknown:
        parser.error("unknown AAC groups " + ", ".join(sorted(unknown)) + "; use --list")
    out.mkdir(exist_ok=True, parents=True)

    def check(name):
        log = out / (name + ".log")
        with log.open("w") as stream:
            result = subprocess.run(cases[name], stdout=stream, stderr=subprocess.STDOUT)
        detail = ""
        if name in ("stock-fate", "fate"):
            tests = [line.split()[1] for line in log.read_text().splitlines() if line.startswith("TEST")]
            detail = f", {len(tests)} FATE cases including {sum('encode' in test for test in tests)} encoder cases"
        print(f"{name} exited {result.returncode}{detail} ({log})", flush=True)
        return name, result.returncode

    with ThreadPoolExecutor(max_workers=len(selected)) as pool:
        results = dict(pool.map(check, selected))
    (out / "status.json").write_text(json.dumps(results, indent=2) + "\n")
    return int(any(results.values()))


if __name__ == "__main__":
    sys.exit(main())
