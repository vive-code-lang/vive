-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Specialization
import Vive.Core.KeyLower

namespace Vive.Compiler.Correspondence.Move
open Core Reference

/-- The requested move changes procedure bindings. Concrete type arguments
    still include their nominal identity, even if absent from the ABI. -/
def instanceName (rename : Link.Renaming) (i : ProcInstance) : ProcInstance :=
  {i with name := rename i.name}

/-- A source move can change the private prefix of generated workers.
    Typed keys keep their operation and type, and helpers keep their recipe names. -/
def worker (left right : Selection.Context) (rename : Link.Renaming) (symbol : String) : String :=
  match Selection.instanceOf left.named symbol with
  | some i => (Selection.symbolOf right.named (instanceName rename i)).getD ""
  | none =>
    if let some (kind,ty) := left.keys.requests.find? fun (k,t) => left.keys.name k t == symbol then
      right.keys.name kind ty
    else
      let stem := KeyLower.helperSymbol left.keys.entry ""
      KeyLower.helperSymbol right.keys.entry (symbol.drop stem.length)

local instance : BEq Keys.Kind := instBEqOfDecidableEq

abbrev Corresponds (left right : Selection.Context) (rename : Link.Renaming) (names : List String) :=
  (∀ n ∈ names, (Selection.instanceOf right.named (worker left right rename n) ==
    (Selection.instanceOf left.named n).map (instanceName rename)) = true) ∧
  ∀ k ∈ left.keys.requests, left.keys.name k.1 k.2 ∈ names →
    k ∈ right.keys.requests ∧ worker left right rename (left.keys.name k.1 k.2) = right.keys.name k.1 k.2

structure Certificate (before after : Checked) (rename : Link.Renaming) (root : String) where
  source : Checked
  moved : Checked
  left : Selection.Names
  right : Selection.Names
  original : before.prepareRoots root = .ok (source,left)
  relocated : after.prepareRoots (rename root) = .ok (moved,right)
  selected : Selection.Validation (Selection.standalone before) before source left root
  reselected : Selection.Validation (Selection.standalone after) after moved right (rename root)
  graph : Link.Certificate source moved (worker selected.context reselected.context rename) root
  entry : worker selected.context reselected.context rename root = rename root
  targets : Corresponds selected.context reselected.context rename graph.names

def certify (before after : Checked) (rename : Link.Renaming) (root : String) :
    Result (Certificate before after rename root) := do
  match h : before.prepareRoots root with
  | .error e => throw e
  | .ok (source,left) =>
    match h' : after.prepareRoots (rename root) with
    | .error e => throw e
    | .ok (moved,right) =>
      let selected ← Selection.validate (Selection.standalone before) before source left root
      let reselected ← Selection.validate (Selection.standalone after) after moved right (rename root)
      let graph ← Link.certify source moved (worker selected.context reselected.context rename) root
      if same : worker selected.context reselected.context rename root = rename root ∧ Corresponds selected.context reselected.context rename graph.names then
        return ⟨source,moved,left,right,h,h',selected,reselected,graph,same.1,same.2⟩
      else throw "a moved procedure selects a different typed implementation"

theorem Certificate.target (cert : Certificate before after rename root)
    (inside : n ∈ cert.graph.names) (old : Selection.instanceOf cert.left n = some i) :
    Selection.instanceOf cert.right (worker cert.selected.context cert.reselected.context rename n) = some (instanceName rename i) := by
  have h := eq_of_beq (cert.targets.1 n inside)
  simpa only [Selection.Validation.context,old,Option.map_some] using h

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

theorem Certificate.key (cert : Certificate before after rename root)
    (used : (kind,t) ∈ cert.selected.keys.requests)
    (inside : cert.selected.keys.name kind t ∈ cert.graph.names) :
    (kind,t) ∈ cert.reselected.keys.requests ∧
      worker cert.selected.context cert.reselected.context rename (cert.selected.keys.name kind t) =
        cert.reselected.keys.name kind t := cert.targets.2 (kind,t) used inside

/-- Transport the source interpretations across both specializations and
    the renaming of their concrete graphs, with a common provider oracle. -/
theorem Certificate.provider (cert : Certificate before after rename root)
    (left : cert.selected.meaning.findProc? root = some a)
    (right : cert.reselected.meaning.findProc? (rename root) = some b) :
    (∃ r, Provider.Execution cert.selected.meaning policy oracle (Machine.frame a args) [] m host r out final ∧
      Link.outcome r = result) ↔
    (∃ r, Provider.Execution cert.reselected.meaning policy oracle (Machine.frame b args) [] m host r out final ∧
      Link.outcome r = result) := by
  obtain ⟨_,_,old,moved,_⟩ := cert.graph.valid.pair cert.graph.contains
  exact (cert.selected.run left old).trans ((cert.graph.provider old moved).trans
    (cert.reselected.run right (by simpa only [cert.entry] using moved)).symm)

end Vive.Compiler.Correspondence.Move
