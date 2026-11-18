"""Import spelling regression; supplied existing provider facts, no Core query."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.component.test_provider_export_groups import FIXTURE, library
from surface.tools.native_frontend import BINARY


class RelativeProviderImport(unittest.TestCase):
    def test_relative_absolute_and_symlink_provider_imports(self):
        projection = library()
        with tempfile.TemporaryDirectory(prefix='vive-relative-provider-') as temporary:
            root = Path(temporary).resolve()
            current = root/'caller'
            current.mkdir()
            output = root/'output'/'nested'
            output.mkdir(parents=True)
            provider = current/'provider.vive'
            provider.write_text((FIXTURE/'provider/root.vive').read_text())
            alias = current/'provider-alias.vive'
            alias.symlink_to(provider.name)
            source = current/'source.vive'
            source.write_text((FIXTURE/'source.vive').read_text())
            requests = [dict(operation='emit-core-export', path=str(source), entry='run',
                             provider=requested, providerInterface=projection.interface,
                             providerOptions=projection.options, outputDir=str(output))
                        for requested in [provider.name, str(provider), alias.name]]
            run = subprocess.run([str(BINARY), 'serve'], cwd=current,
                                 input=''.join(json.dumps(r)+'\n' for r in requests),
                                 capture_output=True, text=True, timeout=30)
            self.assertEqual(run.returncode, 0, run.stderr)
            answers = [json.loads(line) for line in run.stdout.splitlines()]
            self.assertEqual(len(answers), 3)
            imports = []
            for answer in answers:
                self.assertIn('result', answer, answer)
                imports.append(next(line.removeprefix('import ') for line in
                                    answer['result']['core'].splitlines() if line.startswith('import ')))
            # Literal relative spellings selected independently of the exporter.
            self.assertEqual(imports, ['../../caller/provider.vive',
                                       '../../caller/provider.vive',
                                       '../../caller/provider-alias.vive'])
            self.assertEqual([(output/name).resolve() for name in imports], [provider]*3)
            self.assertTrue(alias.is_symlink())


if __name__ == '__main__':
    unittest.main()
