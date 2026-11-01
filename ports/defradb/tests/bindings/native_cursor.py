"""Build the native backward cursor decision and exercise its copied-word ABI."""

import argparse
from pathlib import Path
import tempfile

from .native_words import build_export, check_copy_refusal, check_frame


def check(core, work):
    library, cursor = build_export(core, work, "cursor/native.vive", "backward_next_export", "vive_backward_next")

    # Buffer populated, cursor state, index seek enabled, buffered count.
    check_frame(cursor, [0, 0, 1, 0], 0)  # Fill from the index.
    check_frame(cursor, [0, 0, 0, 0], 1)  # Fill by scanning.
    check_frame(cursor, [1, 0, 0, 2**64 - 1], 2)  # Emit from the populated buffer.
    check_frame(cursor, [1, 0, 1, 0], 3)  # A filled but empty buffer is drained.
    check_frame(cursor, [1, 1, 1, 5], 3)  # Already drained.
    check_frame(cursor, [1, 2, 0, 1], None)  # SkippingUntilAfter is forward-only.
    for length in range(4):
        check_frame(cursor, [0, 0, 1, 0][:length], None)
    check_copy_refusal(library, cursor, [0, 0, 1, 0], 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="Vive core directory with a built nativeC")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args.core.resolve(), Path(work))
    print("Native backward cursor actions and error frames passed")
