"""Replay pre-admission experiments in their original compiler and source tree.

The planner JSON, explicit branch blocks, positional results and named headers
were research controls. Their original tests ran below public Surface admission.
The current driver is exercised by the continuation, row, lexical and unit suites.
"""
import io
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
REVISION = '357e1f21343e527fad9361569a3654a19cde0374'
SUITES = [
    'operation_branches', 'operation_calls', 'operation_literals', 'operation_roles',
    'operation_trees', 'operation_result_frames', 'operation_lexical_inputs',
    'operation_named_results', 'operation_source', 'operation_bodies',
]



class HistoricalOperationProfiles(unittest.TestCase):
    def test_pinned_pre_admission_experiments(self):
        paths = ['surface/compiler','surface/tools','surface/tests/operations',
                 'docs/spec/results','docs/research/results/operation-lexical-plan.json',
                 'core/bench/resource/owned-read/protocol.vive']
        modules = ['surface.tests.component.test_' + name for name in SUITES]
        paths.extend(name.replace('.', '/') + '.py' for name in modules)
        with tempfile.TemporaryDirectory() as directory:
            archive = subprocess.check_output(['git','archive',REVISION,*paths],cwd=ROOT)
            with tarfile.open(fileobj=io.BytesIO(archive)) as snapshot:
                snapshot.extractall(directory,filter='data')
            # This independent provider receipt moved into the private artifact catalog.
            # Its last tracked Git copy is the same fixture at the original reader path.
            receipt = 'docs/research/results/staged-whole-read-surface-units.json'
            (Path(directory)/receipt).write_bytes(subprocess.check_output(
                ['git','show',f'2b47a924dddc759a06e5956086a0750cfdff56f2:{receipt}'],cwd=ROOT))
            run = subprocess.run([sys.executable,'-E','-m','unittest',*modules],cwd=directory,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            self.assertEqual(run.returncode,0,run.stdout)


if __name__=='__main__':
    unittest.main()
