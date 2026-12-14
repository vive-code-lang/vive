-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Model

/-! The outer loop resolves one query. The inner loop compares
    its marker only with positions resolved earlier. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint.Plan
open Adapter

structure Request (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] where
  r : Disjoint.Input K
  id : Nat
  mem : Memory

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
def Request.owner (x : Request K) (i : Nat) := Value.owner x.id (x.r.marks i)
def Request.args (x : Request K) (i : Nat) : Slots :=
  #[some (.reference x.r.map),some x.r.view,some (x.owner i)]
def spec (x : Request K) : Call :=
  let stop := x.r.stop 0 x.r.n
  ⟨x.args 0,x.mem,x.r.policy,x.r.work 0 x.r.n,stop==x.r.n,x.args stop,x.mem⟩

structure Cursor (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] extends Request K where
  i : Nat
  j : Nat
  bound : i ≤ r.n
  saved : Slots

inductive Phase where
  | start | done | lookup (hit : Bool) | write | scan (collision : Bool)
  deriving DecidableEq
def phases : List Phase := [.start,.done,.lookup true,.lookup false,.write,.scan true,.scan false]
theorem covers (k : Phase) : k ∈ phases := by
  cases k <;> try decide
  all_goals rename_i b; cases b <;> decide

namespace Cursor
variable (x : Cursor K)
def call := x.r.query x.i x.mem
def marker := x.r.marker x.i
def prior := x.r.marker x.j
def clean := ∀ l<x.j, x.r.marker l≠x.marker
def more := x.i<x.r.n
def here := x.more ∧ x.r.hit x.i ∧ x.clean
def matches_ : Phase → Prop
  | .start => x.i=0
  | .done => x.i=x.r.n
  | .lookup b => x.more ∧ x.r.hit x.i=b
  | .write => x.here ∧ x.j=x.i
  | .scan b => x.here ∧ x.j<x.i ∧ (x.prior==x.marker)=b
def stop := x.r.stop x.i (x.r.n-x.i)
def work := x.r.work x.i (x.r.n-x.i)
def later := x.r.work (x.i+1) (x.r.n-(x.i+1))
def check (j : Nat) (s : Slots) := {x with j,saved:=s}
def next (h : x.more) (s : Slots) : Cursor K := ⟨x.toRequest,x.i+1,0,h,s⟩

theorem address : x.i.toUInt64.toNat=x.i :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.bound x.r.fit)
theorem spend (h : x.more) : x.work=x.call.work+x.i+2+x.later := by
  unfold work
  rw [show x.r.n-x.i=x.r.n-(x.i+1)+1 by unfold more at h;omega,Disjoint.Input.work]
  rfl
theorem branch (h : x.more) :
    x.stop=if x.r.fresh x.i then x.r.stop (x.i+1) (x.r.n-(x.i+1)) else x.i := by
  unfold stop
  rw [show x.r.n-x.i=x.r.n-(x.i+1)+1 by unfold more at h;omega,Disjoint.Input.stop]
theorem complete (h : x.matches_ .write) : x.r.fresh x.i := by
  apply x.r.fresh_iff.mpr
  intro j lt _
  exact h.1.2.2 j (by rw [h.2];exact lt)
theorem conflict (h : x.matches_ (.scan true)) : x.stop=x.i := by
  have no : ¬ x.r.fresh x.i := fun yes => x.r.fresh_iff.mp yes x.j h.2.1 h.1.2.1 (beq_iff_eq.mp h.2.2)
  rw [x.branch h.1.1,if_neg no]
theorem proceed (h : x.matches_ (.scan false)) (s) : (x.check (x.j+1) s).here := by
  refine ⟨h.1.1,h.1.2.1,?_⟩
  intro l lt
  change l<x.j+1 at lt
  by_cases eq : l=x.j
  · subst l; exact beq_eq_false_iff_ne.mp h.2.2
  exact h.1.2.2 _ (by omega)
end Cursor

variable (K) in
abbrev Group (k : Phase) := {x : Cursor K // x.matches_ k}
def start (r : Request K) : Sigma (Group K) := ⟨.start,⟨r,0,0,Nat.zero_le _,#[]⟩,rfl⟩

end Vive.Core.Reference.Library.WordMap.Disjoint.Plan
