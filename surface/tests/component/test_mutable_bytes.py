"""Check mutable roles and replay the corrected Result transport across both exits."""
import json

from surface.tests.fixtures.mutable_views import ByteCalls, MUTABLE, native

SOURCE = (MUTABLE / 'typed.vive').read_text()
CASES = json.loads((MUTABLE / 'CASES.json').read_text())
TAGS = json.loads((MUTABLE / 'TRANSPORT.json').read_text())['tags']


class MutableBytes(ByteCalls):
    def test_domains_and_mutable_parameters(self):
        self.signatures(self.project(SOURCE), CASES['api_literals'])

    def test_publication_and_visible_edits(self):
        projects = {}
        for case in CASES['original_rows'] + CASES['additive_fill_rows']:
            provider = case['provider']
            if provider not in projects:
                src = SOURCE
                if provider != 'provider.vive':
                    src = SOURCE.partition('proc byte_length')[0] + (MUTABLE / provider).read_text()
                path = self.project(src)
                projects[provider] = path, native(path.parent, CASES['entries'])
            with self.subTest(case=case['id']):
                # The original cohort used named Reply tags. TRANSPORT corrects
                # only the numeric Result tag. Keep all other forecasts intact.
                words = case['expected_words']
                if words:
                    words = [TAGS[case['expected']['reply']], words[1]]
                self.replay(*projects[provider], dict(case, expected_words=words,
                            initial_bytes=bytes.fromhex(case['original_hex']),
                            final_bytes=bytes.fromhex(case['final_hex'])))

    def test_a_worker_must_retain_the_borrow_on_both_exits(self):
        header = next(s for s in SOURCE.splitlines() if s.startswith('pub proc store_byte'))
        cases = [('ok input', 'ok', 'must remain live'),
                 ('err input', 'err', 'must remain live'),
                 ('input:mutbytes', 'input?:mutbytes', 'needs an explicit origin'),
                 ('input:mutbytes', 'input:bytes', 'expected mutbytes'),
                 ('input:mutbytes', 'input:word', 'expected word'),
                 ('store_byte in', 'store_byte<T> in', 'type arguments')]
        for old, new, reason in cases:
            with self.subTest(change=new):
                self.rejects(self.project(SOURCE.replace(header, header.replace(old, new))), reason)

    def test_readonly_borrows_cannot_gain_edit_authority(self):
        for operand in ('src', 'src[0..1]'):
            call = f'pub fn caller(src:bytes):Result<Byte,Code> => store(edit {operand},0,1)?\n'
            self.rejects(self.project(SOURCE + call), 'expected mutbytes')
        self.rejects(self.project('pub fn escape(src:bytes) -> out:mutbytes@src => src\n'),
                     'compatible incoming view')

    def test_mutable_borrows_cannot_be_duplicated(self):
        self.rejects(self.project('pub fn duplicate(edit src:mutbytes) -> left right:mutbytes\n'
                                  '  return src, src\n'), 'live mutable window')
        self.rejects(self.project("""pub fn read(edit src:mutbytes):word
  other := src
  src[0] = 3
  return other[0]
"""), 'live mutable window')
