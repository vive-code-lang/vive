"""Check raw word providers through explicit Surface imports and exit bindings."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.retained_evidence.core_source import for_replay
from surface.tools.native_frontend import Diagnostic, request

PACKET = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission/declarations.json'


def reader(args='arg, yes, no', yes='N(yes)', no='N(no)', callee='deliver'):
    tags = 'Err n:N | Ok n:N' if yes else 'Err | Ok'
    return f"""import "provider.vive" as p
pub domain N = 0..=9
pub variant Answer = {tags} derive copy forget
fn deliver(n:N):Answer
  arg := word(n)
  let yes no out:word
  if try invoke p.{callee}({args})
    return Answer.Ok({yes})
  return Answer.Err({no})
pub fn run(n:N):Answer => deliver(n)?
"""


class NormalWordProfile(unittest.TestCase):
    def setUp(self):
        self.providers = {r['id']: r['provider'] for r in json.loads(PACKET.read_text())['cases']}
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def bind(self, case, source):
        # Draft Core procedures defaulted to public visibility.
        provider = for_replay(self.providers[case]).replace('\nproc ', '\npub proc ')
        (self.root / 'provider.vive').write_text(provider.replace('private proc ', 'proc '))
        return dict(path=str(self.root / 'client.vive'), source=source)

    def test_both_exits_of_the_retained_providers(self):
        for case, source in [('separate-outputs', reader()),
                             ('shared-output', reader('arg, out', 'N(out)', 'N(out)')),
                             ('empty-alternatives', reader('arg', '', '')),
                             ('extra-alternative', reader().replace('Ok n:N', 'Ok n:N | Idle')),
                             ('reserved-export', reader(callee='surface_export'))]:
            with self.subTest(case=case):
                client = self.bind(case, source)
                api = request('api', **client)
                self.assertEqual([p['name'] for p in api['functions']], ['run'])
                for n, tag in ((0, 'Err'), (7, 'Ok')):
                    payload = [] if case == 'empty-alternatives' else [n]
                    actual = request('run', entry='run', inputs=[n], **client)['observation']
                    self.assertEqual(actual, {'status': 'ok', 'result': {'tag': tag, 'payload': payload}})

    def test_the_frame_requires_exact_types_arity_and_visible_targets(self):
        for case, reason in [
            ('extra-success-output', 'expects 4'), ('unused-vacant', 'expects 4'),
            ('missing-success-output', 'expects 2'), ('missing-error-output', 'expects 2'),
            ('nominal-input', 'expected Box'), ('resource-input', 'expected Ticket'),
            ('byte-view-input', 'expected bytes'), ('private-provider', 'p.deliver'),
            ('generic', 'type arguments'), ('key-generic', 'type arguments'),
            ('order-generic', 'type arguments'),
        ]:
            with self.subTest(case=case), self.assertRaisesRegex(Diagnostic, reason):
                request('check', **self.bind(case, reader()))

    def test_adapter_operands_and_tags_are_checked(self):
        for source, reason in [
            (reader('other:arg, yes:yes, no:no'), "missing required frame place 'n'"),
            (reader('yes, no'), 'expects 3'), (reader('arg, arg, yes, no'), 'expects 3'),
            (reader(callee='missing'), 'p.missing'),
            (reader().replace('n:N):Answer', 'n:Answer):Answer'), 'expected an integer'),
            (reader().replace('Answer.Err', 'Answer.Missing'), 'alternative'),
            (reader().replace('N(yes)', 'N(no)'), 'not definitely live'),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request('check', **self.bind('separate-outputs', source))
