"""Receiver understands inherited frames without weakening retained-byte checks."""
import importlib.util
from pathlib import Path
import unittest

PATH = Path(__file__).resolve().parents[1] / 'concurrency/readonly-byte-workers/check.py'
SPEC = importlib.util.spec_from_file_location('readonly_worker_receiver', PATH)
RECEIVER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(RECEIVER)

PROGRAM = '''proc parent in data:bytes val left:word val right:word a?:word b?:word ok = a b err =
  parallel reader data left a | reader data right b -> yes no no no no
end
private proc reader in data:bytes index:word out?:word ok data index out err data index
end
'''


class ReadonlyWorkerReceiver(unittest.TestCase):
    def test_inherited_and_explicit_live_frames_agree(self):
        explicit = PROGRAM.replace('ok = a b err =',
            'ok data left right a b err data left right')
        inherited = RECEIVER.transport(PROGRAM)
        direct = RECEIVER.transport(explicit)
        self.assertEqual(inherited['readers'], direct['readers'])
        self.assertEqual(inherited['parallel'], direct['parallel'])

    def test_parent_cannot_drop_its_immutable_root(self):
        for exits in ('err -', 'err data:vacant left right'):
            with self.subTest(exits=exits), self.assertRaisesRegex(ValueError, 'parent descriptor'):
                RECEIVER.transport(PROGRAM.replace('err =', exits))

    def test_worker_cannot_drop_its_immutable_root(self):
        with self.assertRaisesRegex(ValueError, 'worker descriptor'):
            RECEIVER.transport(PROGRAM.replace('err data index', 'err index'))

    def test_inherited_slots_cannot_be_repeated_or_fabricated(self):
        for spelling in ('ok = data a b', 'ok = missing a b'):
            with self.subTest(spelling=spelling), self.assertRaisesRegex(ValueError, 'invalid Core exit'):
                RECEIVER.transport(PROGRAM.replace('ok = a b', spelling))
