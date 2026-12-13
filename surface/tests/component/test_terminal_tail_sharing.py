"""A return after cleanup can differ from breaking out of the nearest loop."""
import unittest

from surface.tests.fixtures.loop_cleanup import READER, loop, replay

TAIL = 'return finish(move h,Ok(total),replace)?'


class TerminalTailSharing(unittest.TestCase):
    def test_close_refusal_skips_later_narrowing(self):
        source = READER.replace(TAIL, 'return narrow(finish(move h,Ok(total),replace)?,value)?') + '''
fn narrow(take reply:Reply, value:Byte):Reply
  match reply
    Ok(_) => return Ok(Total(Small(value)))
    Err(code) => return Err(code)
'''
        replay(self, source, 'terminal-narrow')

    def test_shadowed_return_value_differs_from_loop_total(self):
        tail = '          on fail fail\n          ' + TAIL
        shadow = READER.replace(tail, '          total:Total := 7\n' + tail)
        replay(self, shadow, 'terminal-shadow')
        replay(self, shadow.replace(tail, '          break'), 'terminal-wrong-shadow')

    def test_nested_return_differs_from_inner_break(self):
        tail = '        on fail fail\n        ' + TAIL
        nested = loop('      while true\n' + tail + '\n      total = 1\n      break')
        replay(self, nested, 'terminal-nested')
        replay(self, nested.replace(tail, '        break'), 'terminal-wrong-nested')

    def test_accumulating_before_break_changes_the_result(self):
        source = READER.replace('if mode == 3 && i == 2 break\n        total += Total(byte)',
                                'total += Total(byte)\n        if mode == 3 && i == 2 break')
        replay(self, source, 'wrong-break')


if __name__ == '__main__':
    unittest.main()
