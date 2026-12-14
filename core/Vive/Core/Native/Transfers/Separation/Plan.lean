-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Native.Transfers.Separation.Views
import Vive.Core.Native.Transfers.Retention

/-! Work backwards from the procedures using disjoint input ranges.
    A call supplies a locally separated pair of windows, or passes a
    demand to its own caller. A named window extends the demand to
    its parent. Whole descriptors lent to callees must be retained. -/
namespace Vive.Core.Native.Transfers.Separation
open Reference

structure Demand where
  proc : String
  source : Nat
  target : Nat
  deriving DecidableEq, Hashable

def fields (pairs : List Demand) : List Formal :=
  pairs.flatMap fun d => [(d.proc,d.source),(d.proc,d.target)]

/-- Retention is required in callees that receive a whole descriptor.
    A caller may open and end several windows in the same slot. -/
def forwarded (p : Checked) (slots : List Formal) :=
  slots.flatMap fun (name,i) => ((p.findProc? name).map (fun q => q.code.toList.flatMap (forwards i))).getD []

def Demand.window (d : Demand) (w : WindowBorrow Nat Arg) : Demand :=
  ⟨d.proc,owner w d.source,owner w d.target⟩

def prior (claims : List Demand) (d : Demand) : Instr → Prop
  | .step (.openWindow w) .. => d.window w ∈ claims
  | .step (.endLoans _) .. => True
  | site => preserves d.source site ∧ preserves d.target site
instance : Decidable (prior claims d site) := by unfold prior; split <;> infer_instance

def initialPair (decl : Proc) (i j : Nat) :=
  ByteRanges.separateArgs decl i j || emptySide decl decl.args.length i j

def admitted (p : Checked) (root : String) (d : Demand) :=
  d.proc = root → (p.findProc? root).any (fun q => initialPair q.decl d.source d.target)
instance : Decidable (admitted p root d) := by unfold admitted; infer_instance

def meets (p : Checked) (claims : List Demand) (parent : String) (d : Demand) (xs : List Nat) (ws : List CallWindow) :=
  match xs[d.source]?,xs[d.target]? with
  | some a,some b => Bytes ws d.source d.target ∧ ((⟨parent,a,b⟩ : Demand) ∈ claims ∨ a=b ∧ Split xs ws d.source d.target)
  | _,_ => (p.findProc? d.proc).any (fun (q : CheckedProc) => emptySide q.decl xs.length d.source d.target) = true
instance : Decidable (meets p claims parent d xs ws) := by unfold meets; split <;> infer_instance

def passing (p : Checked) (claims : List Demand) (parent : String) (d : Demand) : Instr → Prop
  | .step (.call name _ xs ws) .. => name = d.proc → meets p claims parent d xs ws
  | _ => True
instance : Decidable (passing p claims parent d site) := by unfold passing; split <;> infer_instance

def allEdges (p : Checked) (claims : List Demand) :=
  ∀ d ∈ claims, ∀ q ∈ p.procs, ∀ site ∈ q.code.toList,
    passing p claims q.decl.name d site ∧ (d.proc = q.decl.name → prior claims d site)
instance : Decidable (allEdges p claims) := by unfold allEdges; infer_instance

structure Certificate (p : Checked) (root : String) (needed : List Demand) where
  claims : List Demand
  seed : ∀ d ∈ needed, d ∈ claims
  publicAt : ∀ d ∈ claims, admitted p root d
  edges : allEdges p claims
  kept : Retention p (forwarded p (fields claims))

private def parents (p : Checked) (d : Demand) : Result (List Demand) :=
  .ok (p.procs.flatMap fun q => q.code.toList.filterMap fun site => match site with
    | .step (.call name _ xs _) .. =>
      if name ≠ d.proc then none else do
        let a ← xs[d.source]?
        let b ← xs[d.target]?
        if a ≠ b then some ⟨q.decl.name,a,b⟩ else none
    | .step (.openWindow w) .. =>
      if q.decl.name = d.proc ∧ (w.dst = d.source ∨ w.dst = d.target) then some (d.window w) else none
    | _ => none)

def inspect (p : Checked) (root : String) (needed : List Demand) : Result (Certificate p root needed) := do
  let claims ← Analysis.Reachable.reachableFromRoots needed (parents p)
  if seed : ∀ d ∈ needed, d ∈ claims then
    if first : ∀ d ∈ claims, admitted p root d then
      if edge : allEdges p claims then
        let kept ← Retention.inspect p (forwarded p (fields claims))
        return ⟨claims,seed,first,edge,kept⟩
  throw "could not derive disjoint byte ranges at the copy from the public signature and borrowed windows"

end Vive.Core.Native.Transfers.Separation
