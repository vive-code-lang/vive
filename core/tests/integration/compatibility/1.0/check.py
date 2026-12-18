"""Replay the Vive 1.0 callers against their original outcomes."""
from ctypes import c_size_t, c_uint64 as Word, c_void_p
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3]
sys.path.insert(0, str(CORE.parent))

from core.tests.integration.reference_cases import Frame, check_native, load_frame_image
from core.tests.integration.scalar_cases import Probe, check_probes


def check_regions(work):
    # Start at byte 1 to distinguish byte offsets from field ordinals.
    packet = b"\x99\0\x03abc"
    frames = [
        # Mask 2 flips the low byte of cell 1 from '-' to '/'.
        Frame("edit_packet", (), b"\x01---", (0,), True, b"\x02-/-", 0x2F2D),
        Frame("edit_packet", (), b"\x01---", (1,), True, b"\x02--/", 0x2D2F),
        Frame("edit_packet", (), b"\x01--", (0,), False, b"\x01--"),
        Frame("copy_packet", (packet,), b"----", (1,), True, b"abc-", 6),
        Frame("copy_packet", (packet,), b"--", (1,), False, b"ab"),
        Frame("copy_packet", (packet[:-1],), b"----", (1,), False, b"----"),
        Frame("copy_packet", (b"\0\0",), b"", (0,), True, b"", 2),
    ]
    cuts = [
        Frame("partition", (), b"-----", (3,), True, b"L--R-", 5),
        Frame("partition", (), b"-----", (0,), False, b"R----"),
        Frame("partition", (), b"-----", (1,), False, b"LR---"),
        Frame("partition", (), b"-----", (4,), False, b"L---R"),
        Frame("partition", (), b"--", (1,), False, b"LR"),
        Frame("partition", (), b"-----", (6,), False, b"-----"),
    ]
    visits = [
        Frame("visit", (b"",), b"", (0,), True, b"", 37),
        Frame("visit", (b"AB",), b"--", (2,), True, b"M-", 66),
        Frame("visit", (b"AB",), b"-", (2,), False, b"-"),
        Frame("stream", (b"AB",), b"-", (2,), False, b"A"),
        Frame("stream", (b"AB",), b"---", (2,), True, b"AB-", 2),
    ]
    for source, cases in (("packet.vive", frames), ("partition.vive", cuts), ("traversal.vive", visits)):
        image = load_frame_image(CORE, os.environ.get("CC", "cc"), work, HERE / source,
                                 cases, "vive_", ["-O2", "-pthread"])
        check_native(image, "vive_", cases, left=b"\xfa", right=b"\xfb")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check_regions(Path(tmp))
    check_probes(HERE / "quote.vive", [
        # The first fee defaults to 7. The order supplies the caller's fee.
        Probe("quote", [Word, Word], Word, [(8, 13, 92), (2**64 - 1, 0, None)]),
        Probe("serial", [Word], Word, [(0, 1), (2**64 - 1, 0)], HERE / "exit_promises.vive"),
        # 254.75, 255.75 and −0.75 truncate before the byte increment.
        Probe("next_count", [Word], Word,
              [(0x437EC000, 255), (0x437FC000, 0), (0xBF400000, 1),
               (0x43800000, None), (0xBF800000, None), (0x7FC00001, None), (2**32, None)],
              HERE / "counter.vive"),
        # Both zeros share a side. The next negative value crosses the threshold.
        Probe("crossed_zero", [Word, Word], Word,
              [(0, 0x8000000000000000, 0), (0x8000000000000000, 0x8000000000000001, 1),
               (0xFFF0000000000000, 0x8000000000000001, 0), (0xFFF0000000000000, 0x7FF0000000000000, 1),
               (0x7FF8000000000001, 0, None), (0, 0xFFF0000000000001, None)],
              HERE / "crossed.vive"),
        # The saved meter precedes the reset. Both ordinary reads see 2 at entry.
        Probe("readings", [Word], Word, [(0, 22), (7, 729), (2**64 - 1, None)], HERE / "readings.vive"),
        # All three fields precede the reset. It returns the seed, so the result is 112 × seed.
        Probe("ordered_readings", [Word], Word, [(0, 0), (7, 784)], HERE / "readings.vive"),
        # The tens come from the right field, the caller and the left field.
        Probe("column_digits", [Word, Word, Word], Word,
              [(6, 7, 5, 576777), (4, 1, 9, 914111), (2**64 - 1, 7, 5, None)],
              HERE / "worker_columns.vive"),
        Probe("selected_pair", [Word], Word, [(5, 59)], HERE / "worker_columns.vive"),
        Probe("read_digits", [Word], Word, [(5, 5938), (2**64 - 1, None)], HERE / "worker_columns.vive"),
        Probe("numbered_digits", [], Word, [(5955,)], HERE / "worker_columns.vive"),
        Probe("imported_digits", [Word], Word, [(5, 595559), (7, 797779)], HERE / "worker_client.vive"),
        Probe("rejoin", [Word], Word, [(0, 7), (37, 37)], HERE / "slots.vive"),
        Probe("answer", [Word], Word, [(0, None), (1, 103), (5, 5)], HERE / "reply.vive"),
        # Mutually importing workers exchange a value whose type is private to parity.
        Probe("even_digit", [Word], Word, [(0, 1), (7, 0), (8, 1), (10, None)], HERE / "complement.vive"),
        # Refusal edits once. A false value reaches the second call and edits twice.
        Probe("poll", [Word], Word, [(0, 1), (1, 2), (5, 7)], HERE / "poll.vive"),
        # The resident survives both duplicate offers. Reuse the refused offer to replace it.
        Probe("revise", [Word], Word, [(8, 1133), (9, None)], HERE / "map.vive"),
        # Each item costs 5 plus the provider’s fee of 3. Shipment adds the buyer’s fee of 7.
        Probe("invoice", [Word], Word, [(0, 7), (3, 31), (2**61 - 1, 2**64 - 1), (2**61, None)],
              HERE / "invoice.vive"),
        # The rebate excludes shipping. A refused second debit leaves the original balance.
        Probe("purchase", [Word, Word, Word], Word,
              [(100, 30, 5, 68), (35, 30, 5, 3), (34, 30, 5, 34), (29, 30, 5, 29),
               (2**64 - 1, 2**64 - 1, 0, (2**64 - 1) // 10)], HERE / "purchase.vive"),
        Probe("order", [], Word, [(1245,)], HERE / "traversal.vive"),
        # Both digits enter the trace in order. Reading 9 refuses if the predicate needs it.
        Probe("ones", [Word, Word, Word], Word,
              [(1, 2, 9, 129), (1, 1, 9, None), (0, 1, 9, 19), (0, 2, 9, None), (0, 2, 1, 21)],
              HERE / "traversal.vive"),
        Probe("prefix_sum", [c_void_p, c_size_t, Word], Word,
              [(b"", 0, 0), (b"\xff\0\x04", 2, 257), (b"\xff\0\x04", 3, 262), (b"\xff\0\x04", 4, None)],
              HERE / "prefix_sum.vive"),
        # A private big-endian layout selects a row through a renamed table.
        Probe("checksum", [c_void_p, c_size_t], Word,
              [(b"\0\0", 154), (b"\0\x01", 0), (b"\0\x02", 255), (b"\x01\0", None), (b"\0", None)],
              HERE / "status.vive"),
        *(Probe(name, [Word], Word, [(0, 100), (1, 101), (2, 2)], HERE / "ticket.vive")
          for name in ("redeem", "redeem_match")),
    ])
