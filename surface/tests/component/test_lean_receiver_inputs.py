"""Filesystem-only receiver provenance checks; no Lean tool or target runs."""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


PATH = Path(__file__).resolve().parents[1] / 'resources/stack-four/check.py'
SPEC = importlib.util.spec_from_file_location('lean_receiver_guard', PATH)
guard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(guard)


class LeanReceiverInputs(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.core = Path(temporary.name) / 'core'
        self.reader = self.core / 'Reader.lean'
        self.package = self.core / 'runtime/source_io'
        self.write(self.reader, 'import Vive.Core.Run\nimport Vive.Compiler.Load\n')
        self.module('Vive.Core.Run', 'import ViveSourceIO\nimport Init\n')
        self.module('Vive.Compiler.Load', 'import Std.Data.HashMap\n')
        self.module('ViveSourceIO', 'import Lean.LoadDynlib\n', self.package)
        self.write(self.core / 'lakefile.toml',
                   '[[require]]\nname = "viveSourceIO"\npath = "runtime/source_io"\n')
        self.write(self.package / 'lakefile.lean', 'import Lake\n')
        self.write(self.package / 'regular.c', '/* independent fake native input */\n')
        self.library = self.package / '.lake/build/lib/libViveSourceIO.so'
        self.write(self.library, 'fake shared library bytes')

    def write(self, path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def module(self, name, text, package=None):
        root = self.core if package is None else package
        relative = Path(*name.split('.'))
        self.write((root / relative).with_suffix('.lean'), text)
        self.write((root / '.lake/build/lib/lean' / relative).with_suffix('.olean'), 'fake olean')

    def closure(self):
        return guard.lean_project_closure(reader=self.reader, core=self.core)

    def test_local_package_uses_own_source_and_olean_with_old_return_shape(self):
        roots, modules, sdk = self.closure()
        self.assertEqual(roots, ['Vive.Core.Run', 'Vive.Compiler.Load'])
        self.assertEqual(modules['ViveSourceIO'], dict(
            source=self.package / 'ViveSourceIO.lean',
            artifact=self.package / '.lake/build/lib/lean/ViveSourceIO.olean',
            imports=['Lean.LoadDynlib']))
        self.assertEqual(sdk, ['Init', 'Lean.LoadDynlib', 'Std.Data.HashMap'])
        self.assertNotIn('ViveSourceIO', sdk)

    def test_missing_package_olean_fails_even_with_core_shadow_artifact(self):
        (self.package / '.lake/build/lib/lean/ViveSourceIO.olean').unlink()
        self.write(self.core / '.lake/build/lib/lean/ViveSourceIO.olean', 'wrong package')
        with self.assertRaisesRegex(ValueError, 'missing project Lean import artifact'):
            self.closure()

    def test_native_inputs_are_separate_and_include_config_c_and_loaded_library(self):
        _, modules, _ = self.closure()
        with patch.object(sys, 'platform', 'linux'):
            dependencies = guard.lean_native_dependencies(modules, core=self.core)
        self.assertEqual(dependencies, [self.core / 'lakefile.toml',
            self.package / 'lakefile.lean', self.package / 'regular.c', self.library])
        self.assertNotIn(self.library, [m['artifact'] for m in modules.values()])
        before = guard.guarded_identity(self.library)
        self.library.write_text('changed actual shared-library bytes')
        self.assertNotEqual(guard.identity(self.library)['sha256'], before['sha256'])

    def test_missing_native_library_or_c_input_refuses(self):
        _, modules, _ = self.closure()
        with patch.object(sys, 'platform', 'linux'):
            self.library.unlink()
            with self.assertRaisesRegex(ValueError, 'missing required Lean native dependency'):
                guard.lean_native_dependencies(modules, core=self.core)
            self.write(self.library, 'fake library')
            (self.package / 'regular.c').unlink()
            with self.assertRaisesRegex(ValueError, 'missing required Lean native dependency'):
                guard.lean_native_dependencies(modules, core=self.core)

    def test_darwin_uses_dylib_in_exact_initializer_directory(self):
        _, modules, _ = self.closure()
        with patch.object(sys, 'platform', 'darwin'):
            with self.assertRaisesRegex(ValueError, 'libViveSourceIO.dylib'):
                guard.lean_native_dependencies(modules, core=self.core)
            dylib = self.library.with_suffix('.dylib')
            self.write(dylib, 'fake dylib')
            self.assertEqual(guard.lean_native_dependencies(modules, core=self.core)[-1], dylib)

    def test_unrecognized_modules_and_changed_package_declaration_fail_closed(self):
        self.write(self.reader, self.reader.read_text() + 'import Unrecognized.External\n')
        with self.assertRaisesRegex(ValueError, 'unsupported SDK boundary: Unrecognized.External'):
            self.closure()
        self.write(self.reader, 'import Vive.Core.Run\nimport Vive.Compiler.Load\n')
        self.write(self.core / 'lakefile.toml',
                   '[[require]]\nname = "viveSourceIO"\npath = "elsewhere"\n')
        with self.assertRaisesRegex(ValueError, 'unsupported or missing local viveSourceIO'):
            self.closure()

    def test_no_native_dependency_grant_when_package_not_imported(self):
        self.module('Vive.Core.Run', 'import Init\n')
        _, modules, _ = self.closure()
        self.assertEqual(guard.lean_native_dependencies(modules, core=self.core), [])


if __name__ == '__main__':
    unittest.main()
