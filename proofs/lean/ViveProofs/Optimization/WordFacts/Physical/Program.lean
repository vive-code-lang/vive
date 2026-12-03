-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Arguments
import Vive.Core.Optimize.Loops.Inputs

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Vive.Analysis.Reachable

private def callee (q : CheckedProc) (pc : Nat) : Option String := match q.code[pc]? with
  | some (.step (.call target ..) ..) => some target
  | _ => none

def Calls (q : CheckedProc) (pc : Nat) (targets : List String) :=
  ∀ name ts args windows y n, q.code[pc]? = some (.step (.call name ts args windows) y n) →
    name ∈ targets

def Closed (p : Checked) (plan : CallFrame.Plan) (seeds : Seeds) (name : String) (targets : List String) (peers := false) :=
  ∀ q, p.findProc? name = some q → ∃ cert : Identity (usingFormals seeds q) plan (requiredWith seeds (usingFormals seeds q) peers),
    ∀ pc ∈ cert.path.live, Calls q pc targets

private def inspectWorker (p : Checked) (plan : CallFrame.Plan) (seeds : Seeds) (name : String) (peers : Bool) :
    Except String {targets // Closed p plan seeds name targets peers} := do
  match hit : p.findProc? name with
  | none => return ⟨[],by intro _ get; rw [hit] at get; cases get⟩
  | some q =>
    let c := usingFormals seeds q
    let cert ← (inspect plan c (requiredWith seeds c peers)).mapError (fun err => name ++ ": " ++ err)
    return ⟨cert.path.live.filterMap (callee q),by
      intro q' get
      cases Option.some.inj (hit.symm.trans get)
      refine ⟨cert,?_⟩
      intro pc here target ts args ws y n call
      exact List.mem_filterMap.mpr ⟨pc,here,by simp [callee,call]⟩⟩

structure Program (p : Checked) (root : String) (seeds : Seeds) (mode : Mode := .unrestricted) (peers := false) where
  names : List String
  public_ : (seeds root).all Option.isNone
  includes : root ∈ names
  bodies : ∀ name ∈ names, Closed p (retention p mode) seeds name names peers

/-- Each worker supplies the entry constants required by its callees.
The external entry accepts arbitrary inputs. -/
def check (p : Checked) (root : String) (seeds : Seeds) (mode : Mode := .unrestricted) (peers := false) : Except String (Program p root seeds mode peers) := do
  if supplied : (seeds root).all Option.isNone then
    let plan := retention p mode
    let targets := fun name => (inspectWorker p plan seeds name peers).map Subtype.val
    match h : reachableFromRoots [root] targets with
    | .error err => throw err
    | .ok names =>
      have seen := (reachableFromRoots_exact h).2
      return ⟨names,supplied,(seen.1 root).mpr (.root (.head _)),by
        intro name mem q get
        obtain ⟨cs,grab,closed⟩ := seen.2 name mem
        unfold targets at grab
        cases got : inspectWorker p plan seeds name peers <;> simp [got,Except.map] at grab
        rename_i pkg
        cases grab
        obtain ⟨cert,action⟩ := pkg.property q get
        refine ⟨cert,fun pc here nm ts args ws y n at_ => ?_⟩
        have row := action pc here nm ts args ws y n at_
        exact closed _ row⟩
  throw "external entry has specialized inputs"

/-- Select the ordinary call-frame proof first. A by-value foreign
ABI can additionally preserve its scalar arguments on both exits. -/
def inspectProgram (p : Checked) (root : String) (seeds : Seeds) (peers := false) :
    Except String ((mode : Mode) × Program p root seeds mode peers) := do
  if let .ok cert := check p root seeds .unrestricted peers then return ⟨.unrestricted,cert⟩
  return ⟨.byValue,← check p root seeds .byValue peers⟩

def inferred (p : Checked) (root : String) (inputs := Loops.Inputs.build p root) (peers := false) :=
  inspectProgram p root inputs.arguments peers

end ViveProofs.Optimization.WordFacts.Physical
