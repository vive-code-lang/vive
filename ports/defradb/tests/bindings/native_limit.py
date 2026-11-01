"""Build the native limit export and exercise its copied-word ABI."""

import argparse
from pathlib import Path
import tempfile

from .native_words import build_export, check_copy_refusal, check_frame


def check(core, work):
    library, limit = build_export(core, work, "limit/native.vive", "limit_export", "vive_limit_action")

    # Each frame holds bounded, limit, offset, rows polled, and rows returned.
    check_frame(limit, [1, 0, 10, 0, 0], 0)  # Stop before polling even with an offset.
    check_frame(limit, [0, 0, 2, 1, 0], 1)  # Skip the last offset row.
    check_frame(limit, [0, 0, 2, 2, 0], 2)  # Emit the first visible row.
    check_frame(limit, [1, 2, 0, 2, 2], 0)  # The bounded page is full.
    check_frame(limit, [1, 2**64 - 1, 0, 2**63, 2**63], 2)
    for size in range(5):
        check_frame(limit, [1, 0, 10, 0, 0][:size], None)
    check_copy_refusal(library, limit, [0, 0, 2, 2, 0], 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="Vive core directory with a built nativeC")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args.core.resolve(), Path(work))
    print("Native limit actions and short frames passed")
