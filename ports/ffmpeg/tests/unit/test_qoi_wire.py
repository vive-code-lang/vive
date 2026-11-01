import unittest

from qoi_wire import decode_packets, packet


class QoiWire(unittest.TestCase):
    def test_runs_stop_at_packet_boundaries(self):
        red = bytes.fromhex("fe ff 00 00 c0")
        encoded = packet(2, 1, red, channels=3)
        first, second = decode_packets(encoded + encoded, 2, 1)
        self.assertEqual(first.rgb, bytes.fromhex("ff 00 00 ff 00 00"))
        self.assertEqual(second.rgb, first.rgb)
