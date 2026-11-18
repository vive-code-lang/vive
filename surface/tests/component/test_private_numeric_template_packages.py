"""Private package templates use the ordinary checked closed-instance path."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/inference/private-numeric-generics'


class PrivateNumericTemplatePackages(unittest.TestCase):
    def setup_package(self, directory, source):
        graph=Path(directory)
        (graph/'vive.toml').write_bytes((PACKET/'package/vive.toml').read_bytes())
        (graph/'source.vive').write_text(source)
        return graph

    def invoke(self, graph, action, *extra, expected=0):
        run=subprocess.run([ROOT/'vive','package',action,graph,'--cache',graph/'cache',*extra],
            env=dict(os.environ,VIVE_PACKAGE_CORE=str(ROOT/'core/.lake/build/bin/packageCore'),
                     PYTHONDONTWRITEBYTECODE='1'),capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,expected,
                         f'package {action} actual exit {run.returncode}\n{run.stdout}\n{run.stderr}')
        return run

    def test_private_template_package_checks_and_runs_a_closed_entry(self):
        with tempfile.TemporaryDirectory() as directory:
            graph=self.setup_package(directory,(PACKET/'candidate.vive').read_text())
            self.invoke(graph,'check')
            result=self.invoke(graph,'run','--entry','generic_max.run_count','--inputs','0','2')
            self.assertEqual(json.loads(result.stdout),{'status':'ok','result':2})
            self.invoke(graph,'check')

    def test_header_local_type_and_conversion_binder_shadow_package_domain(self):
        with tempfile.TemporaryDirectory() as directory:
            graph=self.setup_package(directory,(PACKET/'package/lexical-shadow.vive').read_text())
            self.invoke(graph,'check')
            for entry,value in [('run_count','2'),('run_byte','255')]:
                result=self.invoke(graph,'run','--entry','generic_max.'+entry,'--inputs',value)
                self.assertEqual(json.loads(result.stdout),{'status':'ok','result':int(value)})

    def test_public_all_T_definition_is_adopted_but_interface_stays_explicit(self):
        candidate=(PACKET/'candidate.vive').read_text()
        with tempfile.TemporaryDirectory() as directory:
            graph=self.setup_package(directory,candidate.replace('max[T]','pub max[T]',1))
            # Package scheme transport intentionally adopts this old role refusal.
            self.invoke(graph,'check')
            result=self.invoke(graph,'run','--entry','generic_max.run_count','--inputs','0','2')
            self.assertEqual(json.loads(result.stdout),{'status':'ok','result':2})
        with tempfile.TemporaryDirectory() as directory:
            graph=self.setup_package(directory,candidate)
            (graph/'interface.vive').write_text('module generic_max; max[T](a:T,b:T)->T;')
            manifest=(graph/'vive.toml').read_text().replace('name = "generic_max"',
                                                         'name = "generic_max"\ninterface = "interface.vive"')
            (graph/'vive.toml').write_text(manifest)
            refused=self.invoke(graph,'check',expected=1)
            self.assertIn('S_UNSUPPORTED',refused.stderr)


if __name__=='__main__':unittest.main()
