# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Paired source changes observed through the ordinary Core frontend."""
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOTS = "a:ref<TaskScope> b:ref<TaskScope>"


def admission(vive):
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "client.vive"
        scope = os.path.relpath(HERE / "scope.vive", tmp)
        imports = (f'import "{scope}" (TaskScope, ClosingScope, Observation, Observations, '
                   'scope_open, scope_spawn, scope_read, scope_close, scope_finish, '
                   'observations_new, observations_push, observations_pop)\n'
                   'import std.owned_vector (Vector)\n')

        def pair(name, good, old, new, diagnostic):
            assert good.count(old) == 1, name
            row = {}
            for arm, source in (("control", good), ("change", good.replace(old, new))):
                path.write_text(imports + source + "\nend\n")
                p = subprocess.run([vive, "check", path], capture_output=True, text=True)
                row[arm] = [p.returncode, p.stderr.strip()]
            results[name] = row
            assert row["control"][0] == 0, (name, row)
            assert row["change"][0] == 1 and diagnostic in row["change"][1], (name, row)

        call = " -> yes no\nyes:\n  fault\nno:\n  fault"
        pair("read other root", f"proc t in {ROOTS} x:Observation@a ok = err =\n"
             "  locals out:word\n  call scope_read a x out" + call,
             "scope_read a", "scope_read b", "different view")
        pair("push other observation", f"proc t in {ROOTS} xs:Observations@a x:Observation@a ok = err =\n"
             "  call observations_push a xs x" + call, "x:Observation@a", "x:Observation@b", "different view")
        pair("pop other collection", f"proc t in {ROOTS} xs:Observations@b ok = err =\n"
             "  locals x:Observation@b\n  call observations_pop b xs x" + call,
             "xs:Observations@b", "xs:Observations@a", "different view")
        pair("move between roots", f"proc t in {ROOTS} old:Observation@a ok = err =\n"
             "  locals new:Observation@a\n  move old new\n  fault",
             "new:Observation@a", "new:Observation@b", "different view")
        alias = """proc t in owner:TaskScope v:word ok = err =
  locals a:ref<TaskScope> b:ref<TaskScope> x:Observation@a out:word
  ref.local a owner
  ref.local b owner
  call scope_spawn a v x else fail
  call scope_read a x out -> done refused
refused:
  drop x
done:
  drop b
  drop a
  return ok
fail:
  drop b
  drop a
  return err"""
        pair("second view of same owner", alias, "scope_read a", "scope_read b", "different view")
        keep = """proc t in owner:TaskScope ok owner err owner
  locals root:ref<TaskScope> xs:Observations@root
  ref.local root owner
  call observations_new root xs else fail
  drop xs
  drop root
  return ok
fail:
  drop root
  return err"""
        pair("collection outlives view", keep, "drop xs\n  drop root", "drop root\n  drop xs", "live read span or reference")
        close = """proc t in owner:TaskScope pending?:ClosingScope ok - err pending
  locals root:ref<TaskScope>
  ref.local root owner
  drop root
  call scope_close owner pending ?
  return ok"""
        pair("close borrowed owner", close, "drop root\n  call scope_close owner pending ?",
             "call scope_close owner pending ?\n  drop root", "live read span or reference")
        retire = """proc t in owner:TaskScope pending?:ClosingScope ok - err pending
  locals root:ref<TaskScope> old:Observation@root n:word
  ref.local root owner
  set n 17
  call scope_spawn root n old else failed_spawn
  drop old
  drop root
  call scope_close owner pending ?
  return ok
failed_spawn:
  drop root
  call scope_close owner pending ?
  return ok"""
        pair("hold old key across root retirement", retire, "drop old\n  drop root",
             "drop root\n  drop old", "live read span or reference")
        consume = "proc t in scope:TaskScope pending?:ClosingScope ok - err pending\n  call scope_close scope pending ?\n  return ok"
        pair("drop open group", consume, "call scope_close scope pending ?", "drop scope", "no implicit disposer")
        pair("fault with open group", consume, "call scope_close scope pending ?\n  return ok", "fault", "no implicit disposer")
        settle = "proc t in pending:ClosingScope ok - err pending\n  call scope_finish pending ?\n  return ok"
        pair("fault after partial join", settle, "call scope_finish pending ?\n  return ok", "fault", "no implicit disposer")
        pair("forge observation", "proc t in root:ref<TaskScope> x?:Observation@root ok = x err =\n"
             "  locals k:word\n  set k 0\n  call scope_spawn root k x ?\n  return ok",
             "call scope_spawn root k x ?", "pack x k", "private to its module")
        pair("forge group", "proc t in x?:TaskScope ok x err -\n  locals k:word\n  set k 0\n  call scope_open x ?\n  return ok",
             "call scope_open x ?", "pack x k", "private to its module")
        pair("read private group handle", "proc t in root:ref<TaskScope> ok = err =\n"
             "  locals k:ref<word>\n  fault", "  fault", "  ref.field k root handle\n  fault", "private to its module")
        pair("escape a local view", "proc t in root:ref<TaskScope> x?:Observation@root ok = x err =\n"
             "  locals other:ref<TaskScope> v:word\n  set v 1\n  call scope_spawn root v x ?\n  return ok",
             "x?:Observation@root", "x?:Observation@other", "incoming view on both exits")
        pair("hide observation in ordinary vector", "proc t in n:word ok = err =\n  locals xs:Vector<word>\n  fault",
             "Vector<word>", "Vector<Observation>", "cannot be stored")
        pair("reuse consumed observation", f"proc t in {ROOTS} x:Observation@a ok = err =\n"
             "  locals out:word\n  call scope_read a x out" + call,
             "call scope_read", "drop x\n  call scope_read", "not definitely live")
        pair("spawn while closing", "proc t in root:ref<TaskScope> obs?:Observation@root ok = obs err =\n"
             "  locals v:word\n  set v 0\n  call scope_spawn root v obs ?\n  return ok",
             "root:ref<TaskScope>", "root:ref<ClosingScope>", "needs ref<")
    return results


if __name__ == "__main__":
    import sys
    print(json.dumps(admission(sys.argv[1]), indent=2))
