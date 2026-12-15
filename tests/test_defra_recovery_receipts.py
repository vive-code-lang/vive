import unittest

from experiments.defra_recovery_receipts import check_retry


class RecoveryBoundaries(unittest.TestCase):
    def setUp(self):
        self.row = dict(retry=dict(method='pwrite64', file='wal_000001.log', offset=100, requested=80,
                                   returned=40, resume=140, remaining=40, file_length=140),
                        after_writer_length=140, commit='disconnected',
                        exit=dict(writer=-9, recovery=-9, stock=0, second=0),
                        recovery=dict(method='ftruncate64', length=100, before=140, after=140))

    def test_distinguish_both_sides_of_truncation(self):
        self.assertEqual(check_retry('cut-before', self.row, 100, 80), 'old')
        with self.assertRaisesRegex(ValueError, 'truncation'):
            check_retry('cut-after', self.row, 100, 80)
        self.row['recovery']['after'] = 100
        self.assertEqual(check_retry('cut-after', self.row, 100, 80), 'old')
        self.row['retry'].update(resume=139, remaining=41)
        with self.assertRaisesRegex(ValueError, 'retry boundary'):
            check_retry('cut-after', self.row, 100, 80)

    def test_acknowledged_replay_must_reach_group_end_before_kill(self):
        self.row.update(commit='ack', after_writer_length=180, debugger_exit=0,
                        recovery=dict(method='pread64', offset=150, requested=30, received=30))
        self.row['exit']['recovery'] = 'killed by debugger'
        self.assertEqual(check_retry('replay-ack', self.row, 100, 80), 'new')
        self.row['recovery']['received'] = 29
        with self.assertRaisesRegex(ValueError, 'replay read'):
            check_retry('replay-ack', self.row, 100, 80)

    def test_retry_cannot_acknowledge_an_incomplete_group(self):
        del self.row['recovery'], self.row['exit']['recovery']
        self.row['commit'] = 'ack'
        with self.assertRaisesRegex(ValueError, 'writer length'):
            check_retry('retry-ack', self.row, 100, 80)
