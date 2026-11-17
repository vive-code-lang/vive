"""UNRUN draft: same-cache caller contracts preserve concrete private body bounds.
Three actual package Reference commands only. Input2 fits BOTH entry domains;
err/3/err therefore distinguishes instantiated bump bounds from public admission.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/inference/private-numeric-generics/package'
CASES=json.loads((PACKET/'BUMP-CACHE.json').read_text())


class PrivateNumericTemplateBodyCache(unittest.TestCase):
    def test_changed_caller_reuses_existing_byte_instance_without_stale_count_body(self):
        package_core=Path(os.environ.get('VIVE_PACKAGE_CORE',ROOT/'core/.lake/build/bin/packageCore')).resolve()
        self.assertTrue(package_core.is_file(),'prebuilt packageCore required; this test never builds one')
        env=dict(os.environ,VIVE_PACKAGE_CORE=str(package_core),PYTHONDONTWRITEBYTECODE='1')
        original=(PACKET/CASES['source']).read_bytes()
        mutation=CASES['source_change'];before=mutation['replace_exact'].encode();after=mutation['with'].encode()
        self.assertEqual(original.count(before),1)
        changed=original.replace(before,after,1)
        private=CASES['private_body_unchanged'].encode();byte=CASES['existing_Byte_instance'].encode()
        for data in (original,changed):
            self.assertEqual(data.count(private),1)
            self.assertEqual(data.count(byte),1)
        versions={'original':original,'changed':changed}
        with tempfile.TemporaryDirectory() as temporary:
            out=Path(temporary);package=out/'ownedpkg';package.mkdir();cache=out/'owned-cache'
            (package/'vive.toml').write_bytes((PACKET/'vive.toml').read_bytes())
            source=package/'source.vive';observations=[]
            for step in CASES['steps']:
                source.write_bytes(versions[step['source']])
                command=[ROOT/'vive','package','run',package,'--cache',cache,
                         '--entry',step['entry'],'--inputs',*map(str,step['inputs'])]
                result=subprocess.run(command,cwd=ROOT,env=env,capture_output=True,text=True,timeout=120)
                observations.append(dict(id=step['id'],argv=list(map(str,command)),exit=result.returncode,
                                         stdout=result.stdout,stderr=result.stderr))
                with self.subTest(phase=step['id']):
                    self.assertEqual(result.returncode,step['expected_exit'],json.dumps(observations,indent=2))
                    self.assertEqual(json.loads(result.stdout),step['expected'],json.dumps(observations,indent=2))
                self.assertEqual(source.read_bytes(),versions[step['source']])
            self.assertEqual(len(observations),3)
            self.assertEqual(source.read_bytes(),original)
            # No exact cache-hit/generation forecast: the same owned path is the
            # context under test, and run itself performs necessary admission.


if __name__=='__main__':unittest.main()
