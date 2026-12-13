"""Inspect a lexical shadow without confusing it with the still-live owner."""
import unittest

from surface.tests.fixtures.packages import workspace
from surface.tests.fixtures.scope_recovery import inspect, line_of, stage
from surface.tools.native_frontend import request


class ScopeOriginProducer(unittest.TestCase):
    def test_disk_and_unsaved_worker_agree_about_the_shadowed_reader(self):
        with workspace() as work:
            path, _ = stage(work, 'shadow-neighbor')
            disk = request('inspect', path=path, entry='run')
            self.assertEqual(request('inspect', path=path, entry='run', source=path.read_text()), disk)
            site, = inspect(path, line_of(path, 'seen:Code := h'))
            outer, inner = [s for s in site['slots'] if s['sourceName'] == 'h']
            self.assertEqual(outer['state'], 'live')
            self.assertIn(outer['name'], site['owners'])
            self.assertEqual(inner['type'], 'Code')
            self.assertNotEqual(inner['name'], outer['name'])
            self.assertIn(inner['name'], site['instruction'])
            call = next(s for s in inspect(path, line_of(path, 'match close(move h)?')) if s['call'])
            self.assertIn(outer['name'], call['instruction'])
            self.assertNotIn(inner['name'], call['instruction'])


if __name__ == '__main__':
    unittest.main()
