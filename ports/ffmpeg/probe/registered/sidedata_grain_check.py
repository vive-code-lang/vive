"""Exercise unnamed H.274 component and piece sections on a decoded AVC frame."""
import argparse
import json
from pathlib import Path
import re
import signal
import subprocess
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "results/h264-idct/streams/high10.h264"


def make_stream(path):
    # H.274 film_grain_characteristics SEI: luma only, one intensity interval
    # [0,250] and two signed model values (7,-2). AVC uses a repetition count.
    def ue(value):
        word = format(value + 1, "b")
        return "0" * (len(word) - 1) + word

    bits = ("0" "00" "0" "00" "0010" "100" "00000000" "001" "00000000" "11111010"
            + ue(13) + ue(4) + ue(0) + "1")
    bits += "0" * (-len(bits) % 8)
    payload = int(bits, 2).to_bytes(len(bits) // 8, "big")
    escaped, zeros = bytearray(), 0
    for octet in bytes([19, len(payload)]) + payload + b"\x80":
        if zeros == 2 and octet <= 3:
            escaped.append(3)
            zeros = 0
        escaped.append(octet)
        zeros = zeros + 1 if octet == 0 else 0
    source = SOURCE.read_bytes()
    at = next(m.start() for m in re.finditer(b"\x00\x00(?:\x00)?\x01.", source) if m.group()[-1] & 31 == 5)
    path.write_bytes(source[:at] + b"\x00\x00\x01\x06" + escaped + source[at:])


def check(stock, vive, work):
    work.mkdir(parents=True, exist_ok=True)
    stream = work / "grain.h264"
    make_stream(stream)

    def run(binary, writer):
        return subprocess.run([binary, "-v", "error", "-export_side_data", "+film_grain",
                               "-show_frames", "-of", writer, stream], capture_output=True)

    # Pinned upstream writers that support an unnamed typed section provide
    # independent field and byte oracles for the same decoded frames.
    document = None
    for writer in ("default", "json", "flat", "ini"):
        ref, candidate = run(stock, writer), run(vive, writer)
        if ref.returncode or candidate.returncode or ref.stdout != candidate.stdout:
            raise AssertionError((writer, ref.returncode, candidate.returncode, candidate.stderr))
        if writer == "json":
            document = json.loads(ref.stdout)
    expected = []
    for frame in document["frames"]:
        for side in frame.get("side_data_list", []):
            if side.get("type") == "h274":
                for component in side["components"]:
                    for piece in component["pieces"]:
                        expected.append((component["bit_depth_luma"], piece["intensity_interval_lower_bound"],
                                         piece["intensity_interval_upper_bound"], piece["comp_model_value"]))
    if not expected or set(expected) != {(10, 0, 250, "7 -2")}:
        raise AssertionError(expected)

    stock_exits = {}
    for writer in ("compact", "csv", "csv=nk=0", "xml"):
        ref, candidate = run(stock, writer), run(vive, writer)
        stock_exits[writer] = ref.returncode
        if candidate.returncode:
            raise AssertionError((writer, candidate.returncode, candidate.stderr))
        if ref.returncode == 0 and ref.stdout != candidate.stdout:
            raise AssertionError((writer, "stock output differs"))
        if ref.returncode not in (0, -signal.SIGSEGV):
            raise AssertionError((writer, ref.returncode, ref.stderr))
        if writer == "xml":
            rows = []
            for component in ElementTree.fromstring(candidate.stdout).iter("component"):
                if component.get("type") != "":
                    continue
                fields = {item.get("key"): item.get("value") for item in component.iter() if item.get("key")}
                if "comp_model_value" in fields:
                    rows.append((int(fields["bit_depth_luma"]), int(fields["intensity_interval_lower_bound"]),
                                 int(fields["intensity_interval_upper_bound"]), fields["comp_model_value"]))
            if rows != expected:
                raise AssertionError((writer, rows, expected))
        else:
            sep = "|" if writer == "compact" else ","
            marker = (sep + "10" + sep + "0" + sep + "250" + sep + "7 -2") if writer == "csv" else sep.join(
                ("component_entry/:bit_depth_luma=10", "piece_entry/:intensity_interval_lower_bound=0",
                 "piece_entry/:intensity_interval_upper_bound=250", "piece_entry/:comp_model_value=7 -2"))
            if candidate.stdout.decode().count(marker) != len(expected):
                raise AssertionError((writer, "missing grain pieces", len(expected)))
    return {"h274_pieces": len(expected), "stock_byte_matches": ["default", "json", "flat", "ini"],
            "checked_unnamed_sections": list(stock_exits), "stock_exit_codes": stock_exits}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--app", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    a = p.parse_args()
    print(json.dumps(check(a.stock.resolve(), a.app.resolve(), a.work.resolve()), indent=2))
