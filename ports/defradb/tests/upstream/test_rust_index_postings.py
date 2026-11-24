import unittest

from rust_index_postings import active_postings


NAMESPACE = [
    '[Systemstore] s/collection/id/test-source-id (970 bytes)',
    '[Systemstore] s/collection/name/Entries (59 bytes)',
    '[Datastore] d/seq/index/1 (4 bytes)',
]
DOC_ID = 'bae-fb6d2512-9c01-54c3-908d-c228df792e41'
OTHER_ID = 'bae-4e5ea1b7-4c69-514d-a0b0-34e8ac5470e0'


class RustPostings(unittest.TestCase):
    def test_decodes_posting_through_rendered_reverse_map(self):
        rows = [
            *NAMESPACE,
            '[Datastore] d/\x01/\x01/\x06other\x00\x01/\ufffd\x11 (0 bytes)',
            f'[Systemstore] s/d/r/\ufffd\x11/{DOC_ID} (40 bytes)',
            f'[Systemstore] s/d/r/\x01/{OTHER_ID} (40 bytes)',
        ]
        self.assertEqual(active_postings('\n'.join(rows)), [{'label': 'other', 'id': DOC_ID}])

    def test_refuses_ambiguous_or_missing_reverse_ids(self):
        rows = [*NAMESPACE, '[Datastore] d/\x01/\x01/\x06other\x00\x01/\ufffd\x11 (0 bytes)']
        with self.assertRaisesRegex(ValueError, 'no reverse document key'):
            active_postings('\n'.join(rows))
        rows.extend([
            f'[Systemstore] s/d/r/\ufffd\x11/{DOC_ID} (40 bytes)',
            f'[Systemstore] s/d/r/\ufffd\x11/{OTHER_ID} (40 bytes)',
        ])
        with self.assertRaisesRegex(ValueError, 'ambiguous rendered Rust document key'):
            active_postings('\n'.join(rows))
