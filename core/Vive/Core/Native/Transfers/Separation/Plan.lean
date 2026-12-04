-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Native.Transfers.Separation.Views
import Vive.Core.Native.Transfers.Retention

/-! Work backwards from the procedures using disjoint input ranges.
    A call supplies a locally separated pair of windows, or passes a
    demand to its own caller. Retention through ordinary operations
    and nested calls connects each use to its activation inputs. -/
namespace Vive.Core.Native.Transfers.Separation
open Reference

structure Demand where
  proc : String
  source : Nat
  target : Nat
  deriving DecidableEq, Hashable

def fields (pairs : List Demand) : List Formal :=
  pairs.flatMap fun d => [(d.proc,d.source),(d.proc,d.target)]

def admitted (p : Checked) (root : String) (d : Demand) :=
  d.proc = root → (p.findProc? root).any (fun q => ByteRanges.separateArgs q.decl d.source d.target)
instance : Decidable (admitted p root d) := by unfold admitted; infer_instance

def origins (parent : String) (d : Demand) (xs : List Nat) : Demand := ⟨parent,xs[d.source]!,xs[d.target]!⟩

def meets (claims : List Demand) (parent : String) (d : Demand) (xs : List Nat) (ws : List CallWindow) :=
  d.source < xs.length ∧ d.target < xs.length ∧
    (origins parent d xs ∈ claims ∨ xs[d.source]! = xs[d.target]! ∧ Split xs ws d.source d.target)
instance : Decidable (meets claims parent d xs ws) := by unfold meets; infer_instance

def passing (claims : List Demand) (parent : String) (d : Demand) : Instr → Prop
  | .step (.call name _ xs ws) .. => name = d.proc → meets claims parent d xs ws
  | _ => True
instance : Decidable (passing claims parent d site) := by unfold passing; split <;> infer_instance

def allCalls (p : Checked) (claims : List Demand) :=
  ∀ d ∈ claims, ∀ q ∈ p.procs, ∀ site ∈ q.code.toList, passing claims q.decl.name d site
instance : Decidable (allCalls p claims) := by unfold allCalls; infer_instance

structure Certificate (p : Checked) (root : String) (needed : List Demand) where
  claims : List Demand
  seed : ∀ d ∈ needed, d ∈ claims
  publicAt : ∀ d ∈ claims, admitted p root d
  calls : allCalls p claims
  kept : Retention p (fields claims)

private def parents (p : Checked) (d : Demand) : Result (List Demand) :=
  .ok (p.procs.flatMap fun q => q.code.toList.filterMap fun site => match site with
    | .step (.call name _ xs _) .. =>
      let r := origins q.decl.name d xs
      if name = d.proc ∧ r.source ≠ r.target then some r else none
    | _ => none)

def inspect (p : Checked) (root : String) (needed : List Demand) : Result (Certificate p root needed) := do
  let claims ← Analysis.Reachable.reachableFromRoots needed (parents p)
  if seed : ∀ d ∈ needed, d ∈ claims then
    if first : ∀ d ∈ claims, admitted p root d then
      if edge : allCalls p claims then
        let kept ← Retention.inspect p (fields claims)
        return ⟨claims,seed,first,edge,kept⟩
  throw "could not derive disjoint byte ranges at the copy from the public signature and call windows"

end Vive.Core.Native.Transfers.Separation
