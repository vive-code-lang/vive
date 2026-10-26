"""Read physical Matroska blocks and authored PCM from the retained Linux fixtures."""
import argparse
import json
from pathlib import Path
import sys
import wave

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[4]))
from recode.av.duration import elements, info


def blocks(path):
    data = path.read_bytes()
    segment = next((a, b) for tag, a, b in elements(data, 0, len(data)) if tag == 0x18538067)
    result = []
    for tag, start, end in elements(data, *segment):
        if tag != 0x1F43B675:
            continue
        cluster = list(elements(data, start, end))
        base = next(int.from_bytes(data[a:b], "big") for sub, a, b in cluster if sub == 0xE7)
        for sub, a, b in cluster:
            if sub == 0xA0:
                a, b = next((lo, hi) for kind, lo, hi in elements(data, a, b) if kind == 0xA1)
            elif sub != 0xA3:
                continue
            # Both tracks in this corpus have one-byte IDs and unlaced packets.
            assert data[a] in (0x81, 0x82) and data[a+3] & 6 == 0
            result.append((data[a] & 127, base + int.from_bytes(data[a+1:a+3], "big", signed=True), data[a+4:b]))
    return result


def readback(media):
    fixtures = json.loads((HERE.parents[2] / "av/b9d23b1/linux/admission/stock.json").read_bytes())["workloads"]
    results = {}
    for case, expected in fixtures.items():
        with wave.open(str(media / "authored" / (case+".wav"))) as f:
            assert (f.getnchannels(), f.getframerate(), f.getsampwidth()) == (1, 48000, 2)
            pcm = f.readframes(f.getnframes())
        assert len(pcm) == 2 * expected["samples"]
        stock = media / "reference" / (case+"-stock.mkv")
        reference = blocks(stock)
        source = blocks(media / "fixtures" / (case+"-input.mkv"))
        assert b"".join(p[2] for p in source if p[0] == expected["input_audio_index"]+1) == pcm
        assert b"".join(p[2] for p in reference if p[0] == 2) == pcm
        count = {track: sum(p[0] == track for p in reference) for track in (1, 2)}
        assert count[1] == expected["expected_pictures"] and sum(count.values()) == len(expected["stock"]["default"])
        observed = results[case] = {"video_packets": count[1], "pcm_packets": count[2], "pcm_bytes": len(pcm),
                                    "video_payload_bytes": sum(len(p[2]) for p in reference if p[0] == 1)}
        for role in ("public", "diagnostic"):
            candidate = media / role / (case+"-candidate.mkv")
            actual = blocks(candidate)
            for track in (1, 2):
                assert [p for p in actual if p[0] == track] == [p for p in reference if p[0] == track]
            assert info(candidate) == info(stock)
            observed[role] = {"per_track_pts_and_payload_equal": True, "physical_packet_order_equal": actual == reference,
                              **info(candidate), "container_bytes": candidate.stat().st_size}
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("media", type=Path, help="extracted retained corpus with authored, fixtures, reference, public and diagnostic subdirectories")
    print(json.dumps(readback(p.parse_args().media), indent=2))
