"""Imported calls preserve the worker's private finalizer and error policy."""
from pathlib import Path
import unittest

from surface.tools.native_frontend import request
from surface.tests.fixtures.compound_scopes import SOURCE, replay


class ModularCompoundScopes(unittest.TestCase):
    def test_forwarding_preserves_the_qualified_worker_on_both_exits(self):
        fn, = request('signature', path=SOURCE / 'entry.vive', entry='w.record_keep')['signatures']
        self.assertEqual(Path(fn['declaration']['file']), SOURCE / 'worker.vive')
        replay(self, SOURCE.parent / 'modular-compound-scopes', imported=True)
