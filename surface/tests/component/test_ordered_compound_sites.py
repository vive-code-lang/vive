"""Aggregate matches can fail with a full or partially settled set of leases."""
import json
import unittest

from surface.tests.fixtures.compound_scopes import SOURCE, native_observer, observe, observers, statement_control
from surface.tests.fixtures.packages import workspace
from surface.tests.native import Diagnostic, load

PACKET = SOURCE.parent / 'ordered-compound-sites'
PARAMETERS = (('original', 'Pair'), ('gate', 'Gate'), ('trip', 'Gate'))


class OrderedCompoundSites(unittest.TestCase):
    def test_selected_arm_before_and_after_the_newest_close(self):
        cases = json.loads((PACKET / 'CASES.json').read_text())
        worker = (PACKET / 'typed.vive').read_text().replace('../compound-failure-scopes/', '')
        control = statement_control(worker, PARAMETERS, ('Pair', 'Trial', 'Choice'))
        for actor in cases['actors']:
            entry = actor + '_case'
            wrappers = observers('run', '', ('Gate', 'Gate'))
            wrappers = wrappers.replace('run_keep(', entry + '(').replace('run_replace(', entry + '(')
            for source in (worker, control):
                with workspace() as work:
                    path = work / 'entry.vive'
                    provider = work / 'provider.vive'
                    path.write_text(source + wrappers)
                    provider.write_bytes((SOURCE / provider.name).read_bytes())
                    binary = native_observer(work, path, provider)
                    for row in cases['rows']:
                        if row['actor'] != actor:
                            continue
                        with self.subTest(case=row['id'], outlined=source == control):
                            native, reference = observe(path, binary, row, 'keep')
                            self.assertEqual(native, row['native'])
                            want = row['reference']
                            self.assertEqual(reference, dict(status='ok' if want['ok'] else 'err',
                                                             result=want['words'] or None))

    def test_five_owned_inputs_must_each_be_settled_once(self):
        body = ('import provider as p (Lease)\n'
                'pub fn finish(take a b c d e:Lease)\n')
        steps = ''.join(f'  invoke p.finish {name} out_{name} either\n' for name in 'edcba')
        with workspace() as work:
            provider = work / 'provider.vive'
            provider.write_bytes((SOURCE / provider.name).read_bytes())
            path = work / 'entry.vive'
            load(path, source=body + steps)
            for change, reason in (('  invoke p.finish e other either\n', 'not definitely live'),
                                   ('  alias := e\n', 'does not permit copying')):
                with self.subTest(change=change), self.assertRaisesRegex(Diagnostic, reason):
                    load(path, source=body + change + steps)


if __name__ == '__main__':
    unittest.main()
