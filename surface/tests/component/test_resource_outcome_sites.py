"""A selected pattern may shadow a live owner without taking its authority."""
from importlib import import_module
import unittest

from surface.tests.fixtures.compound_scopes import compare, native_observer
from surface.tests.fixtures.packages import workspace

packet = import_module('surface.tests.resources.outcome-match-sites.runtime')


class ResourceOutcomeSites(unittest.TestCase):
    def test_only_the_selected_arm_checks_its_payload(self):
        packet.replay(self)

    def test_older_owner_survives_shadowing_and_settles_on_failure(self):
        with workspace() as work:
            path, provider = packet.stage(work, 'result-candidate.vive')
            module, _, body = path.read_text().partition('\n')
            body = body.replace('reply := run(flow,gate)?', 'reply := nested(flow,gate)?')
            path.write_text(module + '\nimport provider as p\n' + body + """
fn nested(gate fail:Gate):Reply
  if try invoke p.open_b(older, denied)
    on fail invoke p.finish(older, unused) either
    reply := run(..)?
    on fail fail
    invoke p.finish(older, ignored) either
    return reply
  return Err(Code(denied))
""")
            binary = native_observer(work, path, provider)
            for row in packet.DATA['rows']:
                if row['actor'] != 'result':
                    continue
                expected = row['native']
                events = ['open:B:ok:2', *expected['events'], 'close:B:ok:0']
                with self.subTest(row=row['id']):
                    compare(self, path, binary, row, 'keep',
                            {**expected, 'events': events, 'finalizations': [1, 1, 0, 0]})


if __name__ == '__main__':
    unittest.main()
