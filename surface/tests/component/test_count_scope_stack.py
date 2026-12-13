"""Counted exits preserve owners across the backedge and the break join."""
import unittest

from surface.tests.component.test_count_owner_stack import program, replay, stage
from surface.tests.fixtures.packages import workspace
from surface.tools.native_frontend import Diagnostic, request


class CountScopeStack(unittest.TestCase):
    def test_error_break_preserves_the_prior_result_through_cleanup(self):
        body = program().replace('total:Total := 0',
                                 'total:Total := 0\n  reply:Reply := Reply.Ok(0)')
        body = body.replace('Err(error) => return Reply.Err(error)', '''Err(error) =>
        reply = Reply.Err(error)
        break''')
        body = body.replace('  return Reply.Ok(total)',
                            '        reply = Reply.Ok(total)\n  return reply')
        replay(self, body)

    def test_consumed_owner_must_not_rejoin_live_path(self):
        source = program() + """
pub fn edges(take held:Lease, limit:Count):Reply
  on fail invoke p.finish(held, unused) either
  for i in ..word(limit)
    on fail fail
    reply := finish(move held, Reply.Ok(0))?
    {edge}
  on fail fail
  return finish(move held, Reply.Ok(0))?
"""
        with workspace() as work:
            path, _ = stage(work, source.replace('{edge}', 'return reply'))
            request('api', path=path)
            for edge in ('continue', 'break', ''):
                with self.subTest(edge=edge):
                    path.write_text(source.replace('{edge}', edge))
                    with self.assertRaisesRegex(Diagnostic, 'held'):
                        request('api', path=path)

    def test_nested_count_can_open_four_more_while_the_outer_owner_survives(self):
        source = program() + """
pub fn outer(take held:Lease, limit:Count):Reply
  on fail invoke p.finish(held, unused) either
  prior:Reply := Reply.Ok(0)
  for i in ..word(limit)
    prior = run(limit, Mode(0))?
    if prior.tag == 1
      break
  on fail fail
  return finish(move held, prior)?
"""
        with workspace() as work:
            path, _ = stage(work, source)
            request('api', path=path)
