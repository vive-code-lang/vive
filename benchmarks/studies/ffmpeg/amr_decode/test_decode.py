"""Check packet selection and the link between complete PCM and the timed decoder."""
from pathlib import Path
import struct
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[3] / 'ports/ffmpeg')]
from amr_decode import resident_job, speech_file


class SpeechClockTests(unittest.TestCase):
    def test_repeated_stream_keeps_one_header_and_whole_mode_changing_frames(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = speech_file(Path(tmp), 'nb-mixed', 8, copies=2).read_bytes()
        self.assertTrue(data.startswith(b'#!AMR\n'))
        sizes = (13, 14, 16, 18, 20, 21, 27, 32)
        cursor = len(b'#!AMR\n')
        for _ in range(2):
            for mode, size in enumerate(sizes):
                self.assertEqual(data[cursor] >> 3 & 15, mode)
                cursor += size
        self.assertEqual(cursor, len(data))

    def test_resident_timer_matches_every_frames_first_pcm_sample(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            job = resident_job('nb-mixed', work, 2, 2, {'stock': 'ffmpeg'}, {'stock': 'client'})
            pcm = bytearray(2 * 160 * 4)
            struct.pack_into('<I', pcm, 0, 17)
            struct.pack_into('<I', pcm, 160 * 4, 23)
            path = work / 'observed'
            path.write_bytes(pcm)
            self.assertEqual(job.observe(path), pcm)
            path.write_text('2 2 4 640 2560 80 900 110 120')
            sample = job.inner_timer(path)
            self.assertEqual((sample['operation_ns'], sample['packet_preload_ns'], sample['warmup_ns']),
                             (900, 110, 120))
            path.write_text('2 2 4 640 2560 40 900')
            with self.assertRaisesRegex(ValueError, 'PCM'):
                job.inner_timer(path)


if __name__ == '__main__':
    unittest.main()
