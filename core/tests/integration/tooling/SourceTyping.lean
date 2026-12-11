-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Typing.Rules
import Vive.Surface.Annotation.Decision
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Correspondence.Whole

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

private def typing (root : FilePath) (candidates : List String) (details : Bool) : IO UInt32 := do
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

open Vive Core Compiler.Correspondence in
/-- The Core loader can admit mixed modules. Validate every concrete
    retained value entry against its entire selected dependency graph. -/
private def program (root : FilePath) (candidates : List String) (details : Bool) : IO UInt32 := do
  let mut unread := 0
  let mut rejected := 0
  let mut admitted := 0
  let mut declarations := 0
  let mut proved := 0
  let mut adapters := 0
  let mut unsupported := 0
  for path in candidates do
    let files ← try Source.load (root / path) catch err =>
      if details then IO.println s!"load\t{path}\t{err}"
      unread := unread+1
      continue
    match Compiler.fromFiles files with
    | .error why =>
      if details then IO.println s!"admit\t{path}\t{why}"
      rejected := rejected+1
    | .ok p =>
      admitted := admitted+1
      let catalog := fileCatalog files p
      let prepare := p.prepareRoots
      for q in p.procs do
        unless Typing.body q do
          declarations := declarations + 1
          continue
        let n := q.decl.name
        match catalog n with
        | .error why =>
          IO.println s!"unclassified\t{path}\t{n}\t{why}"
          unsupported := unsupported+1
        | .ok (some (.value c)) =>
          let check : Except String Unit := do
            let (g,named) ← prepare n
            let v ← Selection.validate (Selection.standalone p) p g named n
            discard <| Whole.certify catalog v
          match check with
          | .ok _ =>
            if c.adapter?.isSome then adapters := adapters+1 else proved := proved+1
          | .error why =>
            IO.println s!"unsupported\t{path}\t{n}\t{why}"
            unsupported := unsupported+1
        | _ => pure ()
  IO.println s!"Roots: {candidates.length} candidates, {unread} load errors, {rejected} admission errors, {admitted} admitted"
  IO.println s!"External and method declarations without a body: {declarations}"
  IO.println s!"Value entry graphs (imports counted per root): {proved} bodies and {adapters} adapters proved, {unsupported} unsupported"
  return if proved > 0 && unsupported == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  let root := FilePath.mk (((args.erase "details").erase "program").headD "..")
  let candidates ← paths root #["grep","-zIlE","^[[:space:]]*module[[:space:]].*;","--","*.vive"]
  let run := if args.contains "program" then program else typing
  run root candidates (args.contains "details")
