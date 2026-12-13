"""Unsaved source and returned signatures stay local to each frontend request."""
import unittest

from surface.tools.native_frontend import request


class AuthoredSnapshot(unittest.TestCase):
    def test_rereading_the_same_entry_uses_the_current_nested_body_and_type(self):
        source = '''pub fn run(flag:bool):bool
  if flag
    if flag return true
  return false
'''
        fields = dict(path='snapshot.vive', source=source, entry='run')
        first = request('run', **fields, inputs=[True])['observation']
        changed = dict(fields, source=source.replace('return true', 'return false'))
        self.assertIs(request('run', **changed, inputs=[True])['observation']['result'], False)
        self.assertIs(first['result'], True)
        signature, = request('signature', **fields)['signatures']
        signature['success'][0]['type'] = 'word'
        self.assertEqual(request('signature', **fields)['signatures'][0]['success'][0]['type'], 'bool')
        self.assertEqual(request('run', **fields, inputs=[True])['observation'], first)


if __name__ == '__main__':
    unittest.main()
