-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Server
import Vive.Editor.Edits

def main : List String → IO UInt32
  | "--coverage" :: dir :: name :: flags => Vive.Editor.Edits.coverage dir name flags
  | "--holes" :: args => Vive.Editor.Holes.command args
  | ["--edit-index"] => Vive.Editor.Edits.run
  | [] | ["--stdio"] => Vive.Editor.serve
  | ["--core-library",path] => Vive.Editor.serve (some path)
  | "--project" :: dir :: options => do
    let project ← Vive.Editor.Project.load (dir :: options).toArray
    Vive.Editor.serve (project := some project)
  | _ => do IO.eprintln "usage: viveLsp [--stdio | --core-library FILE | --project DIR [--feature NAME]...]"; return 2
