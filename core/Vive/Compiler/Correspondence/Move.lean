-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Selection

namespace Vive.Compiler.Correspondence.Move
open Core Reference

/-- The requested move changes procedure bindings. Concrete type arguments
    still include their nominal identity, even if absent from the ABI. -/
def instanceName (rename : Link.Renaming) (i : ProcInstance) : ProcInstance :=
  {i with name := rename i.name}

def worker (left right : Selection.Names) (rename : Link.Renaming) (name : String) : String :=
  ((Selection.instanceOf left name).bind fun i => Selection.symbolOf right (instanceName rename i)).getD ""

abbrev Corresponds (left right : Selection.Names) (rename : Link.Renaming) (names : List String) :=
  ∀ n ∈ names, (Selection.instanceOf right (worker left right rename n) ==
    (Selection.instanceOf left n).map (instanceName rename)) = true

structure Certificate (before after : Checked) (rename : Link.Renaming) (root : String) where
  source : Checked
  moved : Checked
  left : Selection.Names
  right : Selection.Names
  original : before.prepareRoots root = .ok (source,left)
  relocated : after.prepareRoots (rename root) = .ok (moved,right)
  selected : Selection.Certificate (Selection.standalone before) before source left root
  reselected : Selection.Certificate (Selection.standalone after) after moved right (rename root)
  graph : Link.Certificate source moved (worker left right rename) root
  entry : worker left right rename root = rename root
  targets : Corresponds left right rename graph.names

def certify (before after : Checked) (rename : Link.Renaming) (root : String) :
    Result (Certificate before after rename root) := do
  match h : before.prepareRoots root with
  | .error e => throw e
  | .ok (source,left) =>
    match h' : after.prepareRoots (rename root) with
    | .error e => throw e
    | .ok (moved,right) =>
      let selected ← Selection.certify (Selection.standalone before) before source left root
      let reselected ← Selection.certify (Selection.standalone after) after moved right (rename root)
      let graph ← Link.certify source moved (worker left right rename) root
      if same : worker left right rename root = rename root ∧ Corresponds left right rename graph.names then
        return ⟨source,moved,left,right,h,h',selected,reselected,graph,same.1,same.2⟩
      else throw "a moved procedure selects a different typed implementation"

theorem Certificate.target (cert : Certificate before after rename root)
    (inside : n ∈ cert.graph.names) (old : Selection.instanceOf cert.left n = some i) :
    Selection.instanceOf cert.right (worker cert.left cert.right rename n) = some (instanceName rename i) := by
  have h := eq_of_beq (cert.targets n inside)
  simpa only [old,Option.map_some] using h

/-- The two executions are those of the respective prepared entry graphs.
    A change in declaration order may freely change worker numbering. -/
theorem Certificate.run (cert : Certificate before after rename root) :
    before.prepareRoots root = .ok (cert.source,cert.left) ∧
    after.prepareRoots (rename root) = .ok (cert.moved,cert.right) ∧
    ∃ a b, cert.source.findProc? root = some a ∧ cert.moved.findProc? (rename root) = some b ∧
      Link.SameFrame a.decl b.decl ∧
      Link.observation (Machine.exec cert.source policy fuel (Machine.frame a args) [] mem) =
        Link.observation (Machine.exec cert.moved policy fuel (Machine.frame b args) [] mem) := by
  obtain ⟨a,b,ha,hb,_⟩ := cert.graph.valid.pair cert.graph.contains
  refine ⟨cert.original,cert.relocated,a,b,ha,?_,cert.graph.run ha hb⟩
  simpa only [cert.entry] using hb

end Vive.Compiler.Correspondence.Move
