from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))

from ports.ffmpeg.ogg.pages import page
from ports.ffmpeg.vorbis.observations import describe


class VorbisObservations(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)

    def compare(self, kind, stock, checked):
        a = self.root / ("stock." + kind)
        b = self.root / ("checked." + kind)
        a.write_bytes(stock)
        b.write_bytes(checked)
        offset = next(i for i, (x, y) in enumerate(zip(stock, checked)) if x != y)
        return describe(a, b, offset)

    def test_signed_zero_in_second_stereo_frame(self):
        (self.root / "stock.frames").write_text("0,0,0,2,16,h\n0,2,2,3,24,h\n")
        delta = self.compare("f32le", bytes(40), bytes(31) + b"\x80" + bytes(8))
        self.assertEqual(delta.path, ("stock.f32le", "frames", 1, "samples", 1, "channels", 1))
        self.assertEqual((delta.expected, delta.actual), ("0x00000000", "0x80000000"))

    def test_changed_payload_in_continued_packet(self):
        prefix = page(0, 0, 2, 0, [1, 1, 1, 255], b"ICS" + bytes(255))
        a = prefix + page(0, 1, 5, 1024, [2], b"ab")
        b = prefix + page(0, 1, 5, 1024, [2], b"ac")
        delta = self.compare("ogg", a, b)
        self.assertEqual(delta.path, ("stock.ogg", "packets", 0, "payload", 256))
        self.assertEqual((delta.expected, delta.actual), (ord("b"), ord("c")))
