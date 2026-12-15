"""Exercise lane-carried state, its scalar tail and a refusal after prior stores."""
import os
from pathlib import Path
import random
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
SOURCE = HERE / "rows.vive"

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.loop_report import selected
from core.tests.integration.reference_cases import Frame, check_native, load_frame_image


def expected(root, data, initial, lanes):
    size = len(data)
    if not lanes or (root == "neighbour" and lanes > size):
        return None, initial
    row = bytearray(initial)
    for lane in range(min(size, lanes)):
        left = 0
        for i in range(lane, size, lanes):
            if root == "partial" and data[i] == 255:
                return None, bytes(row)
            if root == "neighbour":
                left = (data[i] + row[max(0, i - 1)] + left) & 255
            elif root == "delayed":
                lag = 7 if i < lanes else 11 if i < 2 * lanes else data[i - 2 * lanes]
                left = data[i] ^ lag
            elif root == "previous_index":
                left = (data[i] ^ (7 if i < lanes else i - lanes)) & 255
            elif root == "channel_prefix":
                left = (left + data[i]) & 255
            else:
                left = ((data[i] ^ left) + row[i]) & 255
            row[i] = left
    return size, bytes(row)


def frames():
    roots = ("rolling_row", "channel_prefix", "partial", "neighbour")
    for root in roots:
        offers = selected(CORE / ".lake/build/bin", SOURCE, root, linked=True)
        channels = any(o["kind"] == "channels" for o in offers)
        assert channels == (root in ("rolling_row", "channel_prefix")), (root, offers)
    for root in (*roots, "delayed", "previous_index"):
        for size in (0, 1, 7, 16, 24, 32, 35, 64, 96):
            rng = random.Random(71 + size)
            src = bytes(rng.randrange(255) for _ in range(size))
            initial = rng.randbytes(size)
            for reject in (0, size // 2, size):
                data = src if reject == size else src[:reject] + b"\xff" + src[reject + 1:]
                for lanes in (0, 1, 2, 3, 4, 6, 8, 11, 16, 17):
                    result, row = expected(root, data, initial, lanes)
                    yield Frame(root, (data,), initial, (size, lanes), result is not None, row, result)


if __name__ == "__main__":
    cases = list(frames())
    with tempfile.TemporaryDirectory() as tmp:
        image = load_frame_image(CORE, os.environ.get("CC", "clang"), Path(tmp), SOURCE, cases, "vive_", ["-O3"])
        check_native(image, "vive_", cases)
    print(f"{len(cases)} interleaved, dependent and refusing frames matched")
