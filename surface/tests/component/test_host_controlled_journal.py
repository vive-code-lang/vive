"""Filesystem/crash controls, never a compiler or native qualification."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

runner = import_module('surface.tests.host-ordering.algorithm.run_controlled')
fixtures = import_module('surface.tests.component.test_host_controlled_receiver')


def report():
    return dict(status='running', commands=[], git_commands=[], artifacts=[], fixtures=[], cleanup=[],
                protection={'source': 'exact\nbytes\u0000é'})


def validate(data):
    if data['status'] != 'passed' or len(data['commands']) != 2 or data['commands'][0]['stdout'] != 'partial\nstdout':
        raise ValueError('synthetic receipt refuses')


class HostControlledJournal(unittest.TestCase):
    def test_legacy_synthetic_report_is_identical_and_strictly_validated(self):
        data = fixtures.transcript()
        def strict(value):
            with patch.object(fixtures.e.rt, 'git_read', side_effect=fixtures.synthetic_git):
                return fixtures.e.validate_report(value, fixtures.PLAN, fixtures.OLD, fixtures.BEHAVIOR)
        with tempfile.TemporaryDirectory() as directory:
            journal = runner.CheckpointJournal(directory, data)
            journal.finalize(data, strict); journal.close()
            self.assertEqual((Path(directory) / 'report.json').read_text(), json.dumps(data, indent=2) + '\n')

    def test_mutable_current_rows_metadata_and_partial_streams_round_trip(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            row = dict(label='first', stdout=''); data['commands'].append(row); journal.checkpoint(data)
            row.update(stdout='partial\nstdout', stderr='raw stderr', protected_after=deepcopy(data['protection']))
            # The tail must be captured even when its update precedes the next append.
            data['commands'].append(dict(label='second', stdout='')); journal.checkpoint(data)
            data['artifacts'].append({'core': 'original'}); journal.checkpoint(data)
            data['artifacts'][-1]['rust'] = 'generated'; data['status'] = 'passed'
            journal.finalize(data, validate); journal.close()
            self.assertEqual((Path(directory) / 'report.json').read_text(), json.dumps(data, indent=2) + '\n')

    def test_unsealed_pass_and_torn_seal_never_publish(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            data['status'] = 'passed'; journal.checkpoint(data); journal.close()
            with journal.path.open('ab') as stream: stream.write(b'{"seq":2,"seal":tr')
            state, sealed, torn = runner.recover_journal(journal.path)
            self.assertEqual(state['status'], 'passed'); self.assertFalse(sealed); self.assertTrue(torn)
            with self.assertRaises(ValueError): runner.materialize_journal(journal.path, Path(directory) / 'report.json', validate)

    def test_bad_complete_records_duplicates_gaps_and_reordering_refuse(self):
        bad_rows = (b'{bad}\n', b'{"seq":0,"ops":[]}\n', b'{"seq":1,"seq":1,"ops":[]}\n',
                    b'{"seq":2,"ops":[{"op":"meta","value":{}}]}\n',
                    b'{"seq":1,"ops":[{"op":"append","collection":"commands","index":1,"value":{}}]}\n')
        for bad in bad_rows:
            with self.subTest(bad=bad), tempfile.TemporaryDirectory() as directory:
                journal = runner.CheckpointJournal(directory, report()); journal.close()
                with journal.path.open('ab') as stream: stream.write(bad)
                with self.assertRaises(ValueError): runner.recover_journal(journal.path)

    def test_removed_or_reordered_existing_transaction_refuses(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            for number in range(2):
                data['commands'].append({'stdout': str(number)}); journal.checkpoint(data)
            journal.close(); lines = journal.path.read_bytes().splitlines(True)
            for number, altered in enumerate((lines[:1] + lines[2:], lines[:1] + list(reversed(lines[1:])))):
                path = Path(directory) / ('broken-' + str(number)); path.write_bytes(b''.join(altered))
                with self.assertRaises(ValueError): runner.recover_journal(path)

    def test_lost_earlier_mutation_fails_even_if_validator_would_ignore_it(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            for text in ('partial\nstdout', 'second'):
                data['commands'].append({'stdout': text}); journal.checkpoint(data)
            data['commands'][0]['extra'] = 'late mutation'; data['status'] = 'passed'
            with self.assertRaises(ValueError): journal.finalize(data, validate)
            self.assertFalse(runner.recover_journal(journal.path)[1]); journal.close()

    def test_validator_failure_prevents_sealing(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            with self.assertRaises(ValueError): journal.finalize(data, validate)
            self.assertFalse(runner.recover_journal(journal.path)[1]); journal.close()

    def test_disk_failure_poisoning_prevents_retry(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data); data['status'] = 'failed'
            with patch.object(runner.os, 'fsync', side_effect=OSError('disk full')):
                with self.assertRaises(OSError): journal.checkpoint(data)
            with self.assertRaises(ValueError): journal.checkpoint(data)
            with self.assertRaises(ValueError): journal.finalize(data, validate)
            journal.close()

    def test_records_after_a_seal_refuse_and_publication_failure_leaves_no_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            data['commands'] = [{'stdout': 'partial\nstdout'}, {'stdout': 'second'}]; data['status'] = 'passed'
            with patch.object(runner, '_journal_sync_directory', side_effect=OSError('directory fsync failed')):
                with self.assertRaises(OSError): journal.finalize(data, validate)
            self.assertFalse((Path(directory) / 'report.json').exists())
            self.assertFalse((Path(directory) / 'report.json.tmp').exists()); journal.close()
            with journal.path.open('ab') as stream: stream.write((json.dumps({'seq': journal.seq, 'ops': [{'op': 'meta', 'value': {}}]}) + '\n').encode())
            with self.assertRaises(ValueError): runner.recover_journal(journal.path)

    def test_normalization_and_nonfinite_json_are_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); data['protection']['source'] = directory + '/source'
            normalize = lambda value: runner._journal_decode(json.dumps(value).replace(directory, '$RUN_ROOT'))
            journal = runner.CheckpointJournal(directory, data, normalize)
            journal.checkpoint(data)
            data['protection']['source'] += '.vive'
            journal.checkpoint(data)
            state, _, _ = runner.recover_journal(journal.path)
            self.assertEqual(state['protection']['source'], '$RUN_ROOT/source.vive')
            data['commands'] = [{'stdout': 'partial\nstdout'}, {'stdout': 'second'}]; data['status'] = 'passed'
            journal.finalize(data, validate); journal.close()
            self.assertEqual((Path(directory) / 'report.json').read_text(), json.dumps(normalize(data), indent=2) + '\n')
        self.assertEqual(runner._journal_decode('{"value":1.25}'), {'value': 1.25})
        for value in ('NaN', 'Infinity', '-Infinity', '1e999', '-1e999'):
            with self.subTest(value=value), self.assertRaises(ValueError):
                runner._journal_decode('{"value":' + value + '}')

    def test_failure_snapshot_contains_cleanup_and_captured_streams(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            data['commands'].append({'outcome': 'TimeoutExpired', 'stdout': 'prefix', 'stderr': 'error prefix'})
            journal.checkpoint(data)
            data.update(status='failed', error='post-failure protection capture failed')
            data['cleanup'].append({'path': 'owned.bin', 'removed': True})
            journal.finalize(data, runner.validate_failed_report); journal.close()
            actual = json.loads((Path(directory) / 'report.json').read_text())
            self.assertEqual(actual, data); self.assertTrue(actual['cleanup'][0]['removed'])

    def test_crash_after_validation_or_seal_does_not_manufacture_report(self):
        for stage in ('before-seal', 'before-materialize'):
            with self.subTest(stage=stage), tempfile.TemporaryDirectory() as directory:
                data = report(); journal = runner.CheckpointJournal(directory, data)
                data['commands'] = [{'stdout': 'partial\nstdout'}, {'stdout': 'second'}]; data['status'] = 'passed'
                if stage == 'before-seal':
                    original = journal._write
                    def write(event):
                        if 'seal' in event: raise OSError('crash after validation')
                        return original(event)
                    context = patch.object(journal, '_write', side_effect=write)
                else: context = patch.object(runner, 'materialize_journal', side_effect=OSError('crash after seal'))
                with context, self.assertRaises(OSError): journal.finalize(data, validate)
                self.assertFalse((Path(directory) / 'report.json').exists()); journal.close()
                self.assertEqual(runner.recover_journal(journal.path)[1], stage == 'before-materialize')

    def test_exclusive_paths_and_symlinks_are_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data); journal.close()
            with self.assertRaises(FileExistsError): runner.CheckpointJournal(directory, data)
            target = Path(directory) / 'target'; target.write_text('keep')
            link = Path(directory) / 'journal-link'; link.symlink_to(journal.path.name)
            with self.assertRaises(OSError): runner.recover_journal(link)
            for path in (target, Path(directory) / 'report-link'):
                if path != target: path.symlink_to(target.name)
                with self.assertRaises(FileExistsError): runner.write_report_exclusive(path, {'status': 'failed', 'error': 'x'}, runner.validate_failed_report)
                self.assertEqual(target.read_text(), 'keep')

    def test_recovery_cli_is_non_authoritative_and_exclusive(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data); data['status'] = 'passed'; journal.checkpoint(data); journal.close()
            output = Path(directory) / 'recovered.json'
            with patch('sys.stdout', io.StringIO()): self.assertEqual(runner.recover_main([str(journal.path), '--output', str(output)]), 0)
            recovered = json.loads(output.read_text()); self.assertEqual(recovered['status'], 'incomplete')
            self.assertEqual(recovered['journal_recovery']['recorded_status'], 'passed')
            with patch('sys.stderr', io.StringIO()): self.assertEqual(runner.recover_main([str(journal.path), '--output', str(output)]), 1)
        with tempfile.TemporaryDirectory() as directory:
            data = report(); journal = runner.CheckpointJournal(directory, data)
            data['commands'] = [{'stdout': 'partial\nstdout'}, {'stdout': 'second'}]; data['status'] = 'passed'
            journal.finalize(data, validate); journal.close()
            output = Path(directory) / 'recovered.json'
            with patch('sys.stdout', io.StringIO()): self.assertEqual(runner.recover_main([str(journal.path), '--output', str(output)]), 0)
            self.assertEqual(json.loads(output.read_text())['status'], 'recovered-unvalidated')
            self.assertEqual(json.loads((Path(directory) / 'report.json').read_text()), data)

    def test_progress_is_small_and_cannot_replace_a_receipt(self):
        with tempfile.TemporaryDirectory() as directory:
            data = report(); data['protection']['source'] = 'large raw source' * 1000
            journal = runner.CheckpointJournal(directory, data); journal.progress(data, force=True)
            path = Path(directory) / 'progress.json'; progress = json.loads(path.read_text())
            self.assertTrue(progress['progress_only']); self.assertLess(path.stat().st_size, 1000)
            self.assertNotIn('protection', progress); self.assertFalse((Path(directory) / 'report.json').exists())
            path.unlink(); outside = Path(directory) / 'outside'; outside.write_text('keep'); path.symlink_to(outside.name)
            with self.assertRaises(ValueError): journal.progress(data, force=True)
            self.assertEqual(outside.read_text(), 'keep'); journal.close()

    def test_journal_bytes_scale_linearly(self):
        sizes = []
        for count in (64, 128):
            with tempfile.TemporaryDirectory() as directory:
                data = report(); journal = runner.CheckpointJournal(directory, data)
                for number in range(count):
                    data['commands'].append({'label': str(number), 'stdout': 'x' * 128}); journal.checkpoint(data)
                journal.close(); sizes.append(journal.path.stat().st_size)
        self.assertLess(sizes[1], 2.2 * sizes[0])


if __name__ == '__main__': unittest.main()
