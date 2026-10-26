"""Compare track metadata in the file and pipe pairs produced by duration.py."""
import argparse
import json
from pathlib import Path
import subprocess


def metadata(ffprobe, path):
    result = subprocess.run([ffprobe, "-v", "error", "-show_entries",
                             "stream=index:stream_tags=DURATION,ENCODER:format_tags=ENCODER",
                             "-of", "json", path], capture_output=True, check=True)
    assert not result.stderr, result.stderr
    return json.loads(result.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("ffprobe", "pairs", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    results = {}
    for candidate in sorted(args.pairs.glob("*-vive.mkv")):
        reference = candidate.with_name(candidate.name.removesuffix("-vive.mkv") + "-stock.mkv")
        stock = metadata(args.ffprobe, reference)
        vive = metadata(args.ffprobe, candidate)
        assert vive["streams"] == stock["streams"], (candidate, vive, stock)
        assert vive["format"]["tags"]["ENCODER"] == "Vive"
        results[candidate.name] = vive["streams"]
    assert results
    args.report.write_text(json.dumps(results, indent=2) + "\n")
    print(f"{len(results)} file and pipe track tag pairs matched")
