-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand

/-! Each proposed mask plan comes from the single-worker analysis or
    an observation with per-call input and return masks. The origin of
    each map entry is retained through the recursive solver in Prop. -/
namespace Vive.Core.BitDemand

abbrev Formals := String → Array (Option UInt64)
abbrev Plans := Std.HashMap String Plan

def candidates (g : Checked) : Std.HashMap String CheckedProc :=
  Std.HashMap.ofList (g.procs.filterMap fun p =>
    if p.decl.nativeLeaf.isNone then some (p.decl.name,p) else none)

def batch (wide : List CheckedProc) (args : Formals) : Plans :=
  Std.HashMap.ofList (wide.map fun p => (p.decl.name,analyze p (args p.decl.name)))

inductive Issued (g : Checked) (args : Formals) : String → Plan → Prop
  | fallback (hit : (batch (g.procs.filter hasWide) args)[name]? = some result) : Issued g args name result
  | single (found : p ∈ g.procs) : Issued g args p.decl.name (analyze p (args p.decl.name))
  | observed (name : String) (inputs : Inputs) (exits : Exits) (wide : Bool) :
      Issued g args name (observe ((candidates g).get! name) (args name) inputs exits wide).plan

structure Collected (g : Checked) (args : Formals) where
  plans : Plans
  issued : ∀ (name : String) v, plans[name]? = some v → Issued g args name v

def Collected.empty : Collected g args := ⟨{},by simp⟩

@[inline] def Collected.insert (data : Collected g args) (k : String) (v : Plan)
    (assigned : Issued g args k v) : Collected g args :=
  ⟨data.plans.insert k v,by
    intro name result hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      cases hit
      cases beq_iff_eq.mp eq
      exact assigned
    · exact data.issued _ _ hit⟩
end Vive.Core.BitDemand
