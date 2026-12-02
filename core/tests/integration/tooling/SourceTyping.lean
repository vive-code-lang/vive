-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Annotation.Decision
import Vive.Surface.Frontend

/-! Optional inventory. Run from core/ so the default root is the checkout.
    Included files contain a brace-module header. Admission uses the ordinary
    frontend without a host provider, package manifest or experimental flags. -/
open Vive.Surface System

private def paths (root : FilePath) (args : Array String) : IO (List String) := do
  let paths ← IO.Process.run {cmd := "git",args := #["-C",root.toString] ++ args}
  return (paths.splitOn "\x00").filter (!·.isEmpty)

/-- Project fixtures may import the public Surface library. Mount its
    std modules as an overlay, while keeping local import precedence. -/
private def library (root : FilePath) : IO (Std.HashMap String String) := do
  let mut files := {}
  for path in ← paths root #["ls-files","-z","surface/std/*.vive"] do
    files := files.insert (path.drop 8) (← IO.FS.readFile (root / path))
  return files

def main (args : List String) : IO UInt32 := do
  let details := args.contains "details"
  let root := FilePath.mk ((args.erase "details").headD "..")
  let candidates ← paths root #["grep","-zIlE","^[[:space:]]*module[[:space:]].*;","--","*.vive"]
  let bundled ← library root
  let mut unread := 0
  let mut rejected := 0
  let mut admitted := 0
  let mut typed := 0
  let mut unsupported := 0
  for path in candidates do
    let entry := root / path
    let dir := entry.parent.getD root
    let mut files := bundled
    if ← (dir / "std").isDir then
      for (name,_) in bundled do
        if ← (dir / name).pathExists then files := files.erase name
    let graph ← try ModuleGraph.load entry (files := files) catch err =>
      if details then IO.println s!"load\t{path}\t{err}"
      unread := unread+1
      continue
    match Frontend.admit graph with
    | .error why =>
      if details then IO.println s!"admit\t{path}\t{why}"
      rejected := rejected+1
    | .ok front =>
      admitted := admitted+1
      let m := front.checked
      let instances := m.instances
      for f in m.functions do
        unless f.decl.value matches .function {body := .statements _,..} do continue
        match Annotation.certify m.types instances f with
        | .ok _ => typed := typed+1
        | .error err =>
          IO.println s!"unsupported\t{path}\t{f.path}:{err.site.line}:{err.site.column}\t{f.decl.name.text}\t{err.reason}"
          unsupported := unsupported+1
  IO.println s!"Roots: {candidates.length} candidates, {unread} load errors, {rejected} admission errors, {admitted} admitted"
  IO.println s!"Value bodies (imports counted per root): {typed} proved, {unsupported} unsupported"
  return if typed > 0 && unsupported == 0 then 0 else 1
