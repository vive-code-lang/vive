"""Exercise native export, C compilation and archive reuse through a linked caller."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

CORE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CORE / "tools"))
from native_artifacts import export_local, export_many
from native_objects import assemble_archive, build_client, compile_object

ENTRY = """import "selected.vive" (apply)
pub proc score in val x:word value?:word tag?:word ok = value tag err =
  call apply x value ?
  set tag 77
  return ok
end
"""
HELPER = """pub proc apply in val x:word y?:word ok = y err =
  call adjust x y ?
  return ok
end
proc adjust in val x:word y?:word ok = y err =
  add y x {delta}
  return ok
end
"""


class NativeArtifacts(unittest.TestCase):
    def test_standard_import_reselection(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d).resolve()
            project, library = root / "project", root / "library"
            project.mkdir()
            (project / "main.vive").write_text(
                "import std.value\npub fn run(x:word):word => value.score(x)?\n")
            (project / "std").mkdir()
            (project / "local").mkdir()
            (project / "std/value.vive").symlink_to("../local/std/value.vive")

            def install(directory, step):
                path = directory / "std/value.vive"
                path.parent.mkdir(parents=True)
                path.write_text(f"pub fn score(x:word):word => x + {step}\n")
                return path

            def selected(entry="main.vive", proc="run"):
                metadata = export_many(CORE / ".lake/build/bin/nativeC", entry, root / "out",
                                       [proc, "vive_" + proc], cwd=project)
                return next((project / w["source"]).resolve() for w in metadata["exports"][0]["workers"]
                            if w["procedure"] == "score")

            with patch.dict(os.environ, VIVE_LIBRARY_ROOT=str(library)):
                core = install(library / "core", 1)
                self.assertEqual(selected(), core)
                explicit = ("std/value.vive", "score")
                self.assertEqual(selected(*explicit), core)
                (project / "local/unrelated.vive").touch()
                with patch("native_artifacts.subprocess.run", side_effect=AssertionError("rechecked unchanged import")):
                    self.assertEqual(selected(*explicit), core)
                local = install(project / "local", 2)
                self.assertEqual(selected(*explicit), local)
                with patch("native_artifacts.subprocess.run", side_effect=AssertionError("local file shadowed std")):
                    self.assertEqual(selected(), core)
                other = install(root / "other/core", 3)
                os.environ["VIVE_LIBRARY_ROOT"] = str(root / "other")
                self.assertEqual(selected(), other)

    def test_response_edit(self):
        with tempfile.TemporaryDirectory() as d:
            src, obj, exe, outer, flags = [Path(d) / f for f in ('unit.c','unit.o','run','outer','inner flags')]
            src.write_text('int main(void) { return VALUE; }')
            outer.write_text(f'@"{flags}"')
            cc = os.environ.get("CC","cc")
            for value in (1, 2):
                flags.write_text(f'-DVALUE={value}')
                self.assertTrue(compile_object(src,obj,cc,['@'+str(outer)]))
                self.assertFalse(compile_object(src,obj,cc,['@'+str(outer)]))
                subprocess.run([cc,obj,'-o',exe],check=True)
                self.assertEqual(subprocess.run([exe]).returncode,value)

    def test_changed_header_when_linking_two_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            cc = os.environ.get("CC", "cc")
            (work / "entry.h").write_text('#include "value.h"\nint main(void) { return VALUE; }\n')
            (work / "other.c").write_text("int other;\n")

            def command(output):
                return [cc, "-x", "c", "entry.h", "other.c", "-o", output]

            for value in (3, 7):
                (work / "value.h").write_text(f"#define VALUE {value}\n")
                build_client(work / "main", command, cwd=work)
                self.assertEqual(subprocess.run([work / "main"]).returncode, value)

    def test_public_rename(self):
        with tempfile.TemporaryDirectory() as d:
            modules = Path(d) / 'std'
            modules.mkdir()
            out = Path(d) / 'out'
            native = CORE / '.lake/build/bin/nativeC'
            prefix = ['--public-prefix', 'vive_']
            (modules / 'other.vive').write_text('pub fn keep(x:word):word => x\n')
            export_many(native, 'std/other.vive', out, prefix, cwd=d)
            for name in ('one','two','Two'):
                (modules / 'entry.vive').write_text(f'pub fn {name}(x:word):word => x\n')
                export_many(native, 'std/entry.vive', out, prefix, cwd=d)
                self.assertEqual({p.name for p in out.glob('vive_*')},
                                 {f'vive_{name}.c', f'vive_{name}.abi.h', 'vive_keep.c', 'vive_keep.abi.h'})

    def test_consumer_rebuild(self):
        temporary = tempfile.TemporaryDirectory(prefix="vive consumer ")
        self.addCleanup(temporary.cleanup)
        work = Path(temporary.name)
        native = CORE / ".lake/build/bin/nativeC"
        cc = os.environ.get("CC", "cc")
        flags = ["-O2", "-I", CORE / "runtime"]
        entry, selected, local = (work / name for name in ("entry.vive", "selected.vive", "local.vive"))
        worker, caller, archive = (work / name for name in ("worker.o", "caller.o", "libscore.a"))
        entry.write_text(ENTRY)
        (work / "a.vive").write_text(HELPER.format(delta=1))
        (work / "b.vive").write_text(HELPER.format(delta=3))
        selected.symlink_to("a.vive")
        local.write_text(HELPER.format(delta=2))
        (work / "bindings.h").write_text('#include "vive_score.abi.h"\n#include "local worker.inc"\n')
        (work / "caller.c").write_text("""#include "bindings.h"
int evaluate(void) {
    uint64_t x;
    return vive_local(SEED, &x) ? (int)vive_score(x).out_value : 1;
}
""")
        (work / "main.c").write_text("int evaluate(void); int main(void) { return evaluate(); }\n")

        def timestamps():
            return {p: p.stat().st_mtime_ns for p in (worker, caller, archive) if p.exists()}

        def build(seed=10):
            before = timestamps()
            export_many(native, entry, work, ["score", "vive_score", "--value-root", "vive_score"])
            export_local(native, [local, "apply", "vive_local"], work / "local worker.inc")
            compile_object(work / "vive_score.c", worker, cc, flags)
            compile_object(work / "caller.c", caller, cc, [*flags, f"-DSEED={seed}"])
            assemble_archive(archive, [worker, caller])
            return {p for p, stamp in timestamps().items() if before.get(p) != stamp}

        def evaluate():
            exe = work / "main"
            def command(output):
                return [cc, "main.c", "-L", work, "-lscore", "-o", output]

            build_client(exe, command, cwd=work)
            self.assertFalse(build_client(exe, command, cwd=work))
            return subprocess.run([exe]).returncode

        build()
        self.assertEqual(evaluate(), 13)
        self.assertEqual(build(), set())

        selected.unlink()
        selected.symlink_to("b.vive")
        self.assertEqual(build(), {worker, archive})
        self.assertEqual(evaluate(), 15)

        # Only the generated interface tells the unchanged caller its field moved.
        entry.write_text(ENTRY.replace("value?:word tag?:word", "tag?:word value?:word"))
        self.assertEqual(build(), {worker, caller, archive})
        self.assertEqual(evaluate(), 15)

        local.write_text(HELPER.format(delta=7))
        self.assertEqual(build(), {caller, archive})
        self.assertEqual(evaluate(), 20)

        with patch.dict(os.environ, AR="false"), self.assertRaises(subprocess.CalledProcessError):
            build(seed=20)
        self.assertEqual(evaluate(), 20)
        self.assertEqual(build(seed=20), {archive})
        self.assertEqual(evaluate(), 30)

        assemble_archive(archive, [worker])
        members = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
        self.assertNotIn(caller.name, members)
        self.assertEqual(build(seed=20), {archive})
        self.assertEqual(evaluate(), 30)


if __name__ == "__main__":
    unittest.main()
