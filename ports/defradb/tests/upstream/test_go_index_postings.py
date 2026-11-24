import base64
import json
import unittest

from go_index_postings import active_postings


def log_entries(rows):
    return '\n'.join(json.dumps({'$name': 'db', '$msg': '', key: value}) for key, value in rows)


def schema(short_id):
    collection = {
        'Name': 'Entries',
        'CollectionID': 'test-source-id',
        'IsActive': True,
        'EncryptedIndexes': [],
        'Indexes': [{
            'Name': 'by_label', 'ID': 1, 'Fields': [{'Name': 'label', 'Descending': False}], 'Unique': False,
        }],
    }
    return [
        ('system/collection/id/test-source-id', base64.b64encode(json.dumps(collection).encode()).decode()),
        ('system/collection/shortID/test-source-id', base64.b64encode(short_id).decode()),
    ]


class GoPostings(unittest.TestCase):
    def test_reads_exact_postings_and_ignores_document_data(self):
        doc_id = 'bae-e9ca808b-af6b-5426-9d81-a0575d2d2f2a'
        log = log_entries([
            *schema(b'1'),
            (f'data/\ufffd/\ufffd/\x06after\x00\x01/\x06{doc_id}\x00\x01', ''),
            (f'data/\ufffd/v/{doc_id}/2', base64.b64encode(b'before').decode()),
        ])
        self.assertEqual(active_postings(log), [{'label': 'after', 'id': doc_id}])

    def test_unqualified_prefix_or_encoding_cannot_drop_a_posting(self):
        with self.assertRaisesRegex(ValueError, 'collection short ID'):
            active_postings(log_entries(schema(b'2')))
        with self.assertRaisesRegex(ValueError, 'posting encoding'):
            active_postings(log_entries([*schema(b'1'), ('data/\ufffd/\ufffd/invalid', '')]))
