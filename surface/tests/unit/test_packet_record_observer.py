"""Packet parity compares complete metadata/payload records, not only counts."""
import importlib
import struct
import unittest

inspect_records=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.packet.check').inspect_records


class PacketRecordObserver(unittest.TestCase):
    def test_nonempty_empty_and_signed_timestamp_records_have_exact_extents(self):
        first=struct.pack('=9q',2,0,1,-2**63,-2**63,1,0,1,1200000)+bytes([10,3])
        second=struct.pack('=9q',1,0,0,2,2,1,2,1,1200000)+bytes([5])
        self.assertEqual(inspect_records(first+second),dict(packets=2,packet_bytes=3,recorded_bytes=147,digest=26))
        self.assertEqual(inspect_records(b''),dict(packets=0,packet_bytes=0,recorded_bytes=0,digest=0))
        self.assertEqual(inspect_records(struct.pack('=9q',*([0]*9))),dict(packets=1,packet_bytes=0,recorded_bytes=72,digest=0))

    def test_truncated_metadata_payload_and_negative_sizes_refuse(self):
        for data in (b'x',bytes(71),struct.pack('=9q',2,*([0]*8))+b'x',struct.pack('=9q',-1,*([0]*8))):
            with self.subTest(length=len(data)),self.assertRaises(ValueError):inspect_records(data)


if __name__=='__main__':unittest.main()
