"""Observe nested interpreter modes; a wrong mode must fail before Source imports."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[3]
REPLAY=ROOT/'surface/tests/pattern-scope-composition/replay.py'


class InterpreterModes(unittest.TestCase):
    def invoke(self, args):
        env={k:v for k,v in os.environ.items() if k not in ('PYTHONOPTIMIZE','PYTHONPATH')}
        return subprocess.run(args,cwd=ROOT,env=env,capture_output=True,text=True,timeout=30)

    def test_actual_interpreters_receive_each_explicit_mode(self):
        code='''import importlib.util,json,subprocess,sys
spec=importlib.util.spec_from_file_location('mode_replay',sys.argv[1])
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
flags=m.python_flags()
child=subprocess.check_output([sys.executable,*flags,'-c','import json,sys;print(json.dumps([sys.flags.optimize,sys.dont_write_bytecode]))'],text=True)
print(json.dumps({'parent':sys.flags.optimize,'flags':flags,'child':json.loads(child)}))
'''
        for mode,flags in ((0,[]),(1,['-O']),(2,['-OO'])):
            with self.subTest(mode=mode):
                done=self.invoke([sys.executable,*flags,'-B','-c',code,str(REPLAY)])
                self.assertEqual(done.returncode,0,done.stderr)
                self.assertEqual(done.stderr,'')
                self.assertEqual(json.loads(done.stdout),dict(parent=mode,flags=[*flags,'-B'],child=[mode,True]))

    def test_a_mode_mismatch_refuses_before_any_source_or_provider_is_read(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary);marker=directory/'mode.json'
            # Missing source/provider/snapshot would fail differently after admission.
            done=self.invoke([sys.executable,'-O','-B',str(REPLAY),'--_source','check',
                str(directory/'missing.vive'),str(directory/'missing-provider.vive'),
                str(directory/'missing-snapshot.json'),'--expect-optimize','0','--mode-evidence',str(marker)])
            self.assertNotEqual(done.returncode,0)
            self.assertEqual(done.stdout,'')
            self.assertIn('Source interpreter optimization differs from request',done.stderr)
            mode=json.loads(marker.read_text())
            self.assertEqual(mode['optimization'],1)
            self.assertEqual(mode['expected'],0)
            self.assertEqual(mode['compiler_modules_loaded'],[])
            self.assertIs(mode['dont_write_bytecode'],True)
            self.assertEqual([p.name for p in directory.iterdir()],['mode.json'])

    def test_optimizing_only_an_exec_launcher_does_not_optimize_its_child(self):
        # Negative control reproduces the old argv shape, with no Source import.
        done=self.invoke([sys.executable,'-O','-B',str(REPLAY),'--_exec',sys.executable,'-B',
                          '-c','import sys;print(sys.flags.optimize)'])
        self.assertEqual(done.returncode,0,done.stderr)
        self.assertEqual(done.stdout,'0\n')
        self.assertEqual(done.stderr,'')


if __name__=='__main__':unittest.main()
