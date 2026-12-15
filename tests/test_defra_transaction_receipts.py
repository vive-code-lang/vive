from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from experiments.defra_transaction_receipts import check_case, check_identity


def fixture():
    initial = [dict(_docID='a', seq=1, label='first', handle='first'),
               dict(_docID='b', seq=2, label='second', handle='second')]
    fresh = dict(_docID='z', seq=100, label='first', handle='first')
    rows = [dict(initial[0], label='beta', handle='beta'), initial[1]]
    stock = dict(rows=rows, ids_checked=['a', 'b'], refused_handles=['beta', 'second'],
                 index_fetches={field: {'second': 1, 'beta': 1} for field in ('label', 'handle')})
    second = dict(rows=rows + [fresh], ids_checked=['a', 'b', 'z'], refused_handles=['beta', 'second', 'first'],
                  index_fetches={field: {'second': 1, 'beta': 1, 'first': 1} for field in ('label', 'handle')})
    return dict(status='passed', state='conflict', commits=['409', 'ack'], initial=initial,
                exit=dict(writer=0, stock=0, second=0), reopened=rows, stock=stock, second=second,
                closed_postings=[['beta', 'a'], ['second', 'b']], fresh=fresh,
                fresh_postings=[['beta', 'a'], ['first', 'z'], ['second', 'b']],
                final_postings=[['beta', 'a'], ['first', 'z'], ['second', 'b']])


class TransactionReceipts(unittest.TestCase):
    def test_cli_files_require_independent_metadata_and_exact_installer_order(self):
        with TemporaryDirectory() as tmp:
            paths = [Path(tmp) / name for name in ('stock', 'default', 'native')]
            for path in paths:
                path.write_bytes(path.name.encode())
            digests = {p.name: sha256(p.name.encode()).hexdigest() for p in paths}
            builds = {k: dict(binary_sha256=v) for k, v in digests.items()}
            pin = '1' * 64
            self.assertIsNone(check_identity(builds, pin, None, None))
            self.assertEqual(check_identity(builds, pin, pin, paths), digests)
            with self.assertRaisesRegex(ValueError, 'require --sources'):
                check_identity(builds, pin, None, paths)
            with self.assertRaisesRegex(ValueError, 'independent digest'):
                check_identity(builds, '2' * 64, pin, paths)
            with self.assertRaisesRegex(ValueError, 'mismatch: default'):
                check_identity(builds, pin, pin, [paths[0], paths[2], paths[1]])
            paths[2].write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'mismatch: native'):
                check_identity(builds, pin, pin, paths)

    def test_wrong_winner_despite_consistent_reopens(self):
        row = fixture()
        check_case('conflict', row)
        row['commits'].reverse()
        with self.assertRaisesRegex(ValueError, 'recovered rows'):
            check_case('conflict', row)

    def test_postings_and_index_work_are_independent_of_rows(self):
        for field in ('closed_postings', 'fresh_postings', 'final_postings'):
            with self.subTest(field=field):
                row = fixture()
                row[field][0][1] = 'b'
                with self.assertRaisesRegex(ValueError, 'postings'):
                    check_case('conflict', row)
        row = fixture()
        row['second']['index_fetches']['handle']['beta'] = True
        with self.assertRaisesRegex(ValueError, 'indexed reads'):
            check_case('conflict', row)

    def test_ambiguous_commit_cannot_publish_partial_rows(self):
        row = fixture()
        del row['commits']
        row['exit']['writer'] = -9
        row.update(commit='disconnected', state='new', wal=dict(method='pwrite64', requested=42, forwarded=42),
                   pending_rows=[dict(_docID='a', seq=1, label='alpha', handle='alpha'),
                                 dict(_docID='b', seq=2, label='beta', handle='beta'),
                                 dict(_docID='c', seq=3, label='gamma', handle='gamma')])
        row['reopened'] = row['pending_rows'][:2]
        with self.assertRaisesRegex(ValueError, 'recovered rows'):
            check_case('wal-after', row)
        row['wal']['forwarded'] = 41
        with self.assertRaisesRegex(ValueError, 'WAL forwarding'):
            check_case('wal-after', row)
        with self.assertRaisesRegex(ValueError, 'illegal recovery'):
            check_case('wal-before', row)
