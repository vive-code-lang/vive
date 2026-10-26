"""Compare original input identity and actual output from serial and parallel command exits."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PORT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(PORT))
from recode.stock_check import COLUMNS, RELEASE, REVISION, compare_observation, make_source, media

SERIAL = "a096baad8cf1b459545ac04a481d6772cadd0fe6"
PARALLEL = "c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3"
COMPILER = "07ba3363cd5da14675a82a273c0977d19c17fa09"
OLD = b"preserve this pre-existing output\n"
CASES = {
    "natural": {},
    "cap0": {"cap": 0},
    "cap1": {"cap": 1},
    "cap4": {"cap": 4},
    "past-eof": {"cap": 32},
    "bad-input": {"bad": True},
    "input-output-alias": {"alias": "same"},
    "hardlink-output": {"alias": "hard"},
    "symlink-output": {"alias": "sym"},
    "input-open": {"enc": "input_open:1"},
    "header": {"enc": "header:1"},
    "demux-read": {"dec": "read:6"},
    "decoder-receive": {"dec": "receive:3"},
    "encoder-send": {"enc": "send:5"},
    "packet-write": {"enc": "write:3"},
    "trailer": {"enc": "trailer:1"},
    "encoder-close": {"enc": "encoder_close:1"},
    "output-close": {"enc": "output_close:1"},
    "input-close": {"enc": "input_close:1"},
    "first-frame-allocation": {"enc": "frame_new:1"},
}


def observe(exe, directory, stock, src, options):
    source = directory / "input.mkv"
    source.write_bytes(b"corrupt input" if options.get("bad") else src)
    original = source.read_bytes()
    output = directory / "output.mkv"
    alias = options.get("alias")
    if alias == "same":
        output = source
    elif alias == "hard":
        os.link(source, output)
    elif alias == "sym":
        output.symlink_to(source)
    else:
        output.write_bytes(OLD)
    def identity():
        stat = source.stat()
        return stat.st_dev, stat.st_ino, stat.st_nlink
    original_identity = identity()
    opts = ["-v", "error", "-y", "-threads:v", "1", "-f", "matroska", "-i", source, "-map", "0:v:0",
            "-an", "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1"]
    if "cap" in options:
        opts += ["-frames:v", str(options["cap"])]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_ENCODE_", "VIVE_TRANSCODE_", "VIVE_PARALLEL_", "VIVE_RECODE_"))}
    env.update(VIVE_ENCODE_TRACE="1", VIVE_TRANSCODE_TRACE="1")
    if "enc" in options:
        env["VIVE_ENCODE_FAIL"] = options["enc"]
    if "dec" in options:
        env["VIVE_TRANSCODE_FAIL"] = options["dec"]
    run = subprocess.run([exe, *opts, "-f", "matroska", output], capture_output=True, timeout=15, env=env)
    log = run.stderr.decode()
    if any(s in log for s in ("AddressSanitizer", "runtime error:", "UndefinedBehaviorSanitizer")):
        raise AssertionError(log)
    assert source.read_bytes() == original and identity() == original_identity, ("input changed", exe, options)
    fired = any(line.split()[1:2] == ["reject"] for line in log.splitlines()
                if line.startswith(("VIVE_ENCODE ", "VIVE_TRANSCODE ")))
    if "dec" in options or "enc" in options:
        assert fired, (exe, options, log[-900:])
    data = output.read_bytes()
    observation = None
    if alias:
        assert data == original
        disposition = "source preserved"
    elif data == OLD:
        disposition = "output preserved"
    elif not data:
        disposition = "zero bytes"
    else:
        probe = subprocess.run([stock / "ffprobe", "-v", "error", "-show_streams", output],
                               capture_output=True, timeout=15)
        if probe.returncode == 0:
            disposition = "readable Matroska"
            observation = media(stock / "ffmpeg", stock / "ffprobe", output)
        else:
            disposition = "unprobeable Matroska" if data.startswith(bytes.fromhex("1a45dfa3")) else "unprobeable output"
    result = dict(status=run.returncode, source_bytes=len(original), source_inode_links_and_bytes_preserved=True,
                  destination=disposition, output_bytes=len(data), decoded_pictures=len(observation[2]) if observation else None,
                  fault_observed=fired)
    return result, observation


def compare(name, serial, parallel, stock, src, work):
    observations = []
    for label, exe in (("serial", serial), ("parallel", parallel)):
        folder = work / label
        folder.mkdir()
        observations.append(observe(exe, folder, stock, src, CASES[name]))
    (left, a), (right, b) = observations
    if name == "first-frame-allocation":
        assert left["status"] == right["status"] == 1
        assert left["destination"] == "unprobeable Matroska" and right["destination"] == "output preserved"
    else:
        assert left == right, (name, left, right)
    matched = None
    if a is not None and b is not None:
        for i, mode in enumerate(("normal", "+nofillin")):
            compare_observation(name + "/" + mode, a[i], b[i])
        assert a[2] == b[2] and a[3] == b[3], name
        matched = True
    return {"serial": left, "parallel": right, "same_media": matched}


def run_suite(args):
    stock = args.stock_build.resolve()
    with TemporaryDirectory(prefix="vive-parallel-file-exits-") as tmp:
        root = Path(tmp)
        if args.fixture:
            source = args.fixture
        else:
            source, _, _ = make_source(stock / "ffmpeg", stock / "ffprobe", root, 29,
                                       {section: [] for section in COLUMNS})
        src = source.read_bytes()
        rows = {}
        for name in CASES:
            work = root / name
            work.mkdir()
            rows[name] = compare(name, args.serial, args.parallel, stock, src, work)
    return {"serial_source": SERIAL, "parallel_source": PARALLEL, "compiler": COMPILER,
            "stock_ffmpeg_release": RELEASE, "stock_ffmpeg_git": REVISION, "profile": args.profile, "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--serial", type=Path, required=True, help="diagnostic serial a096baa binary")
    parser.add_argument("--parallel", type=Path, required=True, help="matched diagnostic c2be66d two-worker binary")
    parser.add_argument("--stock-build", type=Path, required=True, help="pinned build with ffmpeg and ffprobe")
    parser.add_argument("--fixture", type=Path, help="optional retained stock 29-picture source MKV")
    parser.add_argument("--profile", choices=("diagnostic", "diagnostic-sanitized"), required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    args.report.write_text(json.dumps(run_suite(args), indent=2) + "\n")
