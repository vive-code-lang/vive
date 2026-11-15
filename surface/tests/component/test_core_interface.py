"""Transport failures must not masquerade as usable checked declarations."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier
from unittest.mock import patch

from surface.compiler.core_interface import CoreSourceRejected, query, query_batch, read_projection


class CheckedQueryBoundary(unittest.TestCase):
    def test_batch_reuses_the_issuer_and_rereads_the_provider(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools').mkdir()
            (root / 'tools/declarations.lean').touch()
            source = root / 'provider.vive'
            source.write_text('first')
            lake = root / 'lake'
            lake.write_text(f'#!{sys.executable}\nfrom pathlib import Path\n'
                            'with Path("refreshes").open("a") as f: f.write("refresh\\n")\n')
            lake.chmod(0o700)
            issuer = root / '.lake/build/bin/declarations'
            issuer.parent.mkdir(parents=True)
            issuer.write_text(f'#!{sys.executable}\nimport json, sys\nfrom pathlib import Path\n'
                              'value = Path(sys.argv[-1]).read_text()\n'
                              'if value == "bad": sys.exit(65)\n'
                              'print(json.dumps(value))\n')
            issuer.chmod(0o700)
            def read(batch=None):
                return read_projection(source, lake=lake, engine='compiled', projection='snapshot', batch=batch)
            with patch('surface.compiler.core_interface.CORE', root):
                with query_batch() as batch:
                    self.assertEqual(read(batch), 'first')
                    source.write_text('second')
                    self.assertEqual(read(batch), 'second')
                    source.write_text('bad')
                    with self.assertRaises(CoreSourceRejected):
                        read(batch)
                source.write_text('third')
                self.assertEqual(read(), 'third')
            self.assertEqual((root / 'refreshes').read_text().splitlines(), ['refresh', 'refresh'])

    def test_source_shapes_use_only_allowlisted_flags_and_refresh_the_selected_tool(self):
        envelope = {'version': 1, 'entry': '/provider.vive', 'sources': []}
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory)/'provider.vive'; source.write_text('')
            for engine in ('interpreted', 'compiled'):
                for shape in ('snapshot', 'sources'):
                    reply = subprocess.CompletedProcess([], 0, json.dumps(envelope), '')
                    with self.subTest(engine=engine, shape=shape), \
                         patch('surface.compiler.core_interface.subprocess.run', side_effect=[reply, reply]) as run:
                        self.assertEqual(read_projection(source, lake=sys.executable, engine=engine, projection=shape), envelope)
                        refresh, execute = [c.args[0] for c in run.call_args_list]
                        self.assertEqual(refresh[1:], ['build', 'declarations' if engine == 'compiled' else 'Vive.Core.Declarations'])
                        self.assertEqual(execute[-2:], ['--'+shape, str(source.resolve())])
                        self.assertEqual('--' in execute, engine == 'interpreted')

    def test_invalid_source_shapes_refuse_before_any_process(self):
        for options in (dict(projection='arbitrary'), dict(projection='snapshot', within=True),
                        dict(projection='sources', script='custom.lean'),
                        dict(engine='compiled', script='custom.lean')):
            with self.subTest(options=options), tempfile.TemporaryDirectory() as directory:
                source = Path(directory)/'provider.vive'; source.write_text('')
                with patch('surface.compiler.core_interface.subprocess.run') as run:
                    with self.assertRaises(ValueError): read_projection(source, lake=sys.executable, **options)
                    run.assert_not_called()

    def test_concurrent_queries_do_not_overlap_build_or_read(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'tools').mkdir(); (root/'tools/declarations.lean').write_text('')
            source = root/'input.vive'; source.write_text('')
            lake = root/'lake'
            lake.write_text('#!'+sys.executable+'''\nfrom pathlib import Path
import sys, time
marker = Path('refresh-in-progress')
if sys.argv[1] == 'build':
    marker.mkdir()  # Exclusive: another build or outstanding read is a failure.
    time.sleep(0.1)
else:
    assert marker.is_dir()
    time.sleep(0.1)
    marker.rmdir()
    print('{"procedures":[],"nominals":[]}')
''')
            lake.chmod(0o700)
            binary = root / '.lake/build/bin/declarations'
            binary.parent.mkdir(parents=True)
            binary.write_text(lake.read_text()); binary.chmod(0o700)
            barrier = Barrier(2)
            def invoke(engine):
                barrier.wait(timeout=5)
                return query(source, lake=lake, engine=engine)
            with patch('surface.compiler.core_interface.CORE',root), ThreadPoolExecutor(2) as pool:
                jobs = [pool.submit(invoke, engine) for engine in ('interpreted', 'compiled')]
                self.assertEqual([job.result(timeout=10) for job in jobs],
                                 [{'procedures':[], 'nominals':[]}]*2)
            self.assertFalse((root/'refresh-in-progress').exists())

    def test_failed_refresh_releases_the_lock_for_the_next_query(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory)/'input.vive'; source.write_text('')
            failed = subprocess.CompletedProcess([],1,'first refresh failed','')
            passed = subprocess.CompletedProcess([],0,'{"procedures":[],"nominals":[]}','')
            with patch('surface.compiler.core_interface.subprocess.run',side_effect=[failed,passed,passed]):
                with self.assertRaisesRegex(RuntimeError,'dependency build failed'):
                    query(source,lake=sys.executable)
                self.assertEqual(query(source,lake=sys.executable),{'procedures':[], 'nominals':[]})

    def invoke(self, stdout, code=0, stderr=''):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'input.vive'
            source.write_text('unused by transport fixture')
            result = subprocess.CompletedProcess([], code, stdout, stderr)
            with patch('surface.compiler.core_interface.subprocess.run', side_effect=[
                    subprocess.CompletedProcess([], 0, 'dependency current', ''), result]):
                return query(source, lake=sys.executable)

    def test_rejected_program_cannot_publish_partial_json(self):
        with self.assertRaisesRegex(RuntimeError, 'rejected the program'):
            self.invoke('{"procedures":[],"nominals":[]}', 1, 'ticket must be vacant')

    def test_lean_stdout_diagnostic_survives_query_failure(self):
        message = "error: object file 'Vive/Core/Declarations.olean' does not exist"
        with self.assertRaises(RuntimeError) as caught:
            self.invoke(message, 1, 'toolchain detail')
        self.assertIn('stdout:\n' + message, str(caught.exception))
        self.assertIn('stderr:\ntoolchain detail', str(caught.exception))

    def test_failure_output_is_bounded_without_losing_either_tail(self):
        with self.assertRaises(RuntimeError) as caught:
            self.invoke('x' * 5000 + 'stdout end', 2, 'y' * 5000 + 'stderr end')
        diagnostic = str(caught.exception)
        self.assertLess(len(diagnostic), 6100)
        self.assertIn('stdout end', diagnostic)
        self.assertIn('stderr end', diagnostic)
        with self.assertRaisesRegex(RuntimeError, 'status 2'):
            self.invoke('', 2)

    def test_toolchain_shim_keeps_its_executable_name(self):
        with tempfile.TemporaryDirectory() as directory:
            shim = Path(directory) / 'lake'
            shim.symlink_to(sys.executable)
            source = Path(directory) / 'input.vive'; source.write_text('')
            result = subprocess.CompletedProcess([], 0, '{"procedures":[],"nominals":[]}', '')
            with patch('surface.compiler.core_interface.subprocess.run', return_value=result) as run:
                query(source, lake=shim)
                self.assertEqual(run.call_args.args[0][0], str(shim))

    def test_dependency_failure_cannot_publish_stale_query_facts(self):
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'input.vive';source.write_text('')
            failed=subprocess.CompletedProcess([], 1, 'dependency source error', 'build failed')
            with patch('surface.compiler.core_interface.subprocess.run', return_value=failed) as run:
                with self.assertRaisesRegex(RuntimeError, 'dependency build failed'):
                    query(source,lake=sys.executable)
                self.assertEqual(run.call_count,1)
                self.assertEqual(run.call_args.args[0][1:], ['build','Vive.Core.Declarations'])

    def test_query_runs_only_after_dependency_refresh(self):
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'input.vive';source.write_text('')
            result=subprocess.CompletedProcess([],0,'{"procedures":[],"nominals":[]}', '')
            with patch('surface.compiler.core_interface.subprocess.run',return_value=result) as run:
                query(source,lake=sys.executable)
                commands=[call.args[0] for call in run.call_args_list]
                self.assertEqual(len(commands),2)
                self.assertEqual(commands[0][1:],['build','Vive.Core.Declarations'])
                self.assertEqual(commands[1][1:4],['env','lean','--run'])

    def test_non_json_or_wrong_envelope_is_not_an_interface(self):
        for text in ('partial {', 'null', '[]', '{}', '{"procedures":{},"nominals":[]}',
                     '{"procedures":[{"name":false}],"nominals":[]}'):
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                self.invoke(text)

    def test_query_preserves_unknown_metadata_for_inspection(self):
        # Query tooling is not a lowering whitelist; it must not silently erase
        # nested type data or future metadata while displaying a Core contract.
        interface = {'procedures': [{'name': 'p', 'formals': [
            {'name': 'loan', 'ty': {'kind': 'ref', 'element': {'kind': 'nominal',
             'name': 'Box', 'arguments': [{'kind': 'parameter', 'name': 'T'}]}},
             'entry': False, 'ok': True, 'err': False, 'loanFrom': 'source'}]}],
            'nominals': [], 'futureMetadata': {'value': [3, 1, 2]}}
        self.assertEqual(self.invoke(json.dumps(interface)), interface)

    def test_compiled_refresh_and_lexical_argument_transport(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'input.vive'; source.write_text('')
            result = subprocess.CompletedProcess([], 0, '{"procedures":[],"nominals":[]}', '')
            for within in (False, True):
                with patch('surface.compiler.core_interface.subprocess.run', return_value=result) as run:
                    query(source, lake=sys.executable, within=within, engine='compiled')
                    commands = [call.args[0] for call in run.call_args_list]
                    self.assertEqual(commands[0][1:], ['build', 'declarations'])
                    self.assertTrue(commands[1][0].endswith('/.lake/build/bin/declarations'))
                    self.assertEqual(commands[1][1:], ['--within', str(source.resolve())] if within else [str(source.resolve())])

    def test_compiled_build_failure_cannot_run_a_stale_executable(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'input.vive'; source.write_text('')
            failed = subprocess.CompletedProcess([], 1, 'compile failed', 'old binary remains')
            with patch('surface.compiler.core_interface.subprocess.run', return_value=failed) as run:
                with self.assertRaisesRegex(RuntimeError, 'dependency build failed'):
                    query(source, lake=sys.executable, engine='compiled')
                self.assertEqual(run.call_count, 1)

    def test_unknown_engine_is_rejected_before_querying(self):
        with patch('surface.compiler.core_interface.subprocess.run') as run:
            with self.assertRaisesRegex(ValueError, 'engine'):
                query('does-not-exist', engine='cached')
            run.assert_not_called()
