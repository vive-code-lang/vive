# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compile both sides of each source-level custody change."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def admission(vive):
    rows = {}
    with tempfile.TemporaryDirectory() as td:
        probe = Path(td) / "probe.vive"
        files = os.path.relpath(HERE / "files.vive", td)
        imports = (f'import "{files}" (FileScope, FileRecovery, FileObservation, Finished, OpenFile, '
                   'Selected, files_spawn, files_recover, file_close, file_poll, file_take, '
                   'recovery_poll, recovery_take, recovery_finish)\n'
                   'import std.owned_vector (Vector, vector_push, vector_release_empty)\n')

        def case(name, source, old, new, diagnostic):
            assert source.count(old) == 1, name
            row = []
            for variant in [source, source.replace(old, new)]:
                probe.write_text(imports + variant + "\nend\n")
                p = subprocess.run([vive, "check", probe], capture_output=True, text=True)
                row.append([p.returncode, p.stderr.strip()])
            rows[name] = row
            assert row[0][0] == 0 and row[1][0] == 1 and diagnostic in row[1][1], (name, row)

        poll = """proc t in a:ref<FileScope> b:ref<FileScope> x:FileObservation@a ready?:Finished@a ok a b ready err a b x
  call file_poll a x ready ?
  return ok"""
        case("wrong scope", poll, "file_poll a", "file_poll b", "different view")
        take = """proc t in root:ref<FileScope> ready:Finished@root f?:OpenFile ok root f err root
  call file_take root ready f ?
  return ok"""
        case("pending is not finished", take, "ready:Finished", "ready:FileObservation", "Finished")
        case("take after observation consumed", take, "call file_take", "drop ready\n  call file_take",
             "not definitely live")
        file = "proc t in f:OpenFile ok - err f\n  call file_close f ?\n  return ok"
        case("drop an open file", file, "call file_close f ?", "drop f", "no implicit disposer")
        case("close twice", file, "return ok", "call file_close f ?\n  return ok", "not definitely live")
        closed = "proc t in rest:FileRecovery ok - err rest\n  call recovery_finish rest ?\n  return ok"
        case("fault with recovery", closed, "call recovery_finish rest ?\n  return ok", "fault", "no implicit disposer")
        chosen = """proc t in s:Selected r?:FileRecovery f?:OpenFile ok r f err r
  call recovery_take s r f ?
  return ok"""
        case("abandon selected result", chosen, "call recovery_take s r f ?\n  return ok", "fault", "no implicit disposer")
        selection = """proc t in r:FileRecovery s?:Selected ok s err r
  locals number:word
  set number 0
  call recovery_poll r s ?
  return ok"""
        case("forge a recovery key", selection, "call recovery_poll r s ?", "pack s r number", "private to its module")
        case("forge a file", take, "call file_take root ready f ?", "locals fd:word\n  drop ready\n  set fd 0\n  pack f fd",
             "private to its module")
        vec = "proc t in files:Vector<OpenFile> ok - err files\n  call vector_release_empty<OpenFile> files ?\n  return ok"
        case("implicitly discard a file vector", vec, "call vector_release_empty<OpenFile> files ?", "drop files",
             "no implicit disposer")
        case("erase a scoped ticket inside a vector", "proc t in n:word ok = err =\n  locals xs:Vector<word>\n  fault",
             "Vector<word>", "Vector<FileObservation>", "cannot be stored")
        opened = "proc t in scope:FileScope r?:FileRecovery ok r err r\n  call files_recover scope r -> done done\ndone:\n  return ok"
        case("fault with outstanding group", opened, "call files_recover scope r -> done done\ndone:\n  return ok",
             "fault", "no implicit disposer")
        case("spawn through recovery", "proc t in r:ref<FileScope> v:word x?:FileObservation@r ok = x err =\n"
             "  call files_spawn r v v x ?\n  return ok", "r:ref<FileScope>", "r:ref<FileRecovery>", "needs ref<")
        retained = """proc t in files:Vector<OpenFile> file:OpenFile ok files err files file
  call vector_push<OpenFile> files file else retain
  return ok
retain:
  return err"""
        case("lose file on unsuccessful push", retained, "return err", "drop file\n  return err", "not definitely live")
    return rows
