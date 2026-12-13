"""Every continuing edge must preserve the reader for the rest of the loop."""
import unittest

from surface.tests.fixtures.loop_cleanup import READER, SOURCE, loop
from surface.tools.native_frontend import Diagnostic, request


class LoopFailureScopes(unittest.TestCase):
    def refusal(self, source, message):
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=SOURCE, source=source)
        self.assertIn(message, caught.exception.message)

    def test_custody_changes_on_each_loop_edge(self):
        close = '      invoke p.close_reader(h,data) either'
        for body, message in [
            ('      i += 1\n' + close, "different ownership states for 'h'"),
            (close + '\n      continue', "different ownership states for 'h'"),
            (close + '\n      break', "'h' is not definitely live"),
            ('      copy := h\n      i += 1', "'Reader' does not permit copying"),
        ]:
            with self.subTest(body=body):
                self.refusal(loop(body), message)

    def test_iteration_local_owner_must_be_settled_before_break(self):
        body = '''      if try invoke p.open_reader(extra,data)
        invoke p.close_reader(extra,unused) either
        break
      i += 1'''
        source = loop(body)
        request('check', path=SOURCE, source=source)
        self.refusal(source.replace('        invoke p.close_reader(extra,unused) either\n', ''),
                     "different ownership states for 'extra'")
        self.refusal(source.replace('        break', '        invoke p.close_reader(extra,again) either'),
                     "'extra' is not definitely live")
        self.refusal(source.replace('finish(move h,Ok(total)', 'finish(move extra,Ok(total)'),
                     "unknown place 'extra'")

    def test_success_and_refusal_both_require_settlement(self):
        self.refusal(READER.replace('    on fail fail\n    return finish(move h,Ok(total),replace)?',
                                    '    return Ok(total)'), "'h' must be vacant")
        self.refusal(READER.replace('    on fail invoke p.close_reader(h,ignored) either\n', '', 1),
                     "'h' must be vacant")
        self.refusal(READER.replace('on fail invoke p.close_reader', 'on fail invoke p.read_reader'),
                     "different ownership states for 'h'")


if __name__ == '__main__':
    unittest.main()
