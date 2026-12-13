-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Files
import Vive.Compiler.Entries
import Vive.Compiler.Package.Admitted
import Vive.Core.Typing.Signature

/-! Admit the source and select its entries independently of the proof
    readers. -/
namespace Vive.Compiler.Coverage
open Core

inductive Evidence where
  | standalone (source : Option Correspondence.FileSource)
  | package (units : List Package.Unit) (sources : List Package.Admitted)

structure FileInput where
  program : Checked
  root : String
  evidence : Evidence

def FileInput.admit (files : Source.Files) (configure : Program → Result Program := pure) : Result FileInput := do
  let src := Correspondence.FileSource.of files
  let checked ← src.check configure
  return ⟨checked,files.texts.head!.1,.standalone (some src)⟩

def publicEntries (p : Checked) (evidence : Evidence) (origin? : Option String) : List CheckedProc :=
  match evidence,origin? with
  | .standalone (some src),some root =>
    let labels := Entries.labelsIn src.toFiles root
    p.procs.filter fun q => !(Entries.publicNames labels q).isEmpty
  | _,_ => p.procs.filter fun q => !q.decl.isPrivate && origin?.all (· == q.decl.origin)

def ownedByFile (path : String) (q : CheckedProc) : Bool :=
  q.decl.origin == path

def ownedByPackage (identity : String) (q : CheckedProc) : Bool :=
  (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")

/-- The local runtime bodies in declaration order, including private helpers. -/
def inventoryEntries (p : Checked) (owned : CheckedProc → Bool) : List CheckedProc :=
  p.procs.filter fun q => owned q && Typing.body q && q.decl.params.isEmpty

end Vive.Compiler.Coverage
