"""Retained sources and programs must survive a legacy skipped patch in a Git worktree."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmarks.toolchain_sources import archive, prepare_core, retained_product_cache

ROOT = Path(__file__).resolve().parents[3]
PATCH = ROOT / "benchmarks/studies/ffmpeg/reservation_products/filters/sources/aggregate/freeze-shared-13.patch"

CLIENT = """#include <stdio.h>
#if __has_include("zip.h")
#include "zip.h"
static unsigned result(void) { return vv_zip_splat8(37)[0]; }
#else
static unsigned result(void) { return 0; }
#endif
int main(void) { printf("%u\\n", result()); }
"""


def git(cwd, *args):
    return subprocess.check_output(["git", "-C", cwd, "-c", "user.name=Vive benchmark test",
                                   "-c", "user.email=benchmark@example.invalid", *args],
                                  text=True, stderr=subprocess.STDOUT).strip()


def build(source, executable):
    executable.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["cc", "-std=c11", "-I", source / "runtime", "-xc", "-", "-o", executable],
                   input=CLIENT, text=True, check=True)


class RetainedSourceTest(unittest.TestCase):
    def test_reissue_keeps_existing_worktree_programs(self):
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            repo, worktree = folder / "repo", folder / "worktree"
            repo.mkdir()
            git(repo, "init", "-q")
            (repo / ".gitignore").write_text(".research-cache/\n")
            (repo / "core/runtime").mkdir(parents=True)
            (repo / "core/runtime/empty.h").write_text("/* Initial runtime. */\n")
            git(repo, "add", ".")
            git(repo, "commit", "-qm", "test(benchmarks): seed a runtime snapshot")
            base = git(repo, "rev-parse", "HEAD")
            git(repo, "apply", PATCH)
            git(repo, "add", "core/runtime/zip.h")
            git(repo, "commit", "-qm", "test(benchmarks): retain the zip runtime")
            revision = git(repo, "rev-parse", "HEAD")
            git(repo, "worktree", "add", "--quiet", "--detach", worktree, base)

            cache = worktree / ".research-cache"
            old = cache / "issuers" / revision
            archive(repo, base, ["core/runtime"], old)
            # This reproduces the earlier successful Git invocation inside the ignored cache.
            git(old, "apply", PATCH)
            legacy = cache / "products" / "worker"
            build(old / "core", legacy)
            self.assertEqual(subprocess.check_output([legacy], text=True), "0\n")

            new_cache = retained_product_cache(cache, [(revision, PATCH)], legacy.parent)
            source = prepare_core(repo, cache, revision, base=base, patch=PATCH)
            worker = new_cache / "products" / "worker"
            build(source, worker)
            self.assertEqual(subprocess.check_output([worker], text=True), "37\n")
            self.assertEqual(subprocess.check_output([legacy], text=True), "0\n")
            self.assertEqual(source, prepare_core(repo, cache, revision, base=base, patch=PATCH))
            self.assertEqual(new_cache, retained_product_cache(cache, [(revision, PATCH)], legacy.parent))

            # A real legacy issuer with the applied patch can reuse its existing programs.
            correct = worktree / ".research-cache/correct"
            archive(repo, revision, ["core/runtime"], correct / "issuers" / revision)
            self.assertEqual(correct, retained_product_cache(correct, [(revision, PATCH)], correct / "products"))

            # Out-of-checkout prepared programs can use a supplied compiler without an issuer cache.
            outside = folder / "prepared"
            (outside / "products").mkdir(parents=True)
            self.assertEqual(outside, retained_product_cache(outside, [(revision, PATCH)], outside / "products"))
            missing = cache / "missing-issuer"
            (missing / "products").mkdir(parents=True)
            self.assertNotEqual(missing, retained_product_cache(missing, [(revision, PATCH)], missing / "products"))
