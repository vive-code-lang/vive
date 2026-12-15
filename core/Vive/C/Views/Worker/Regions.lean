-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Labels

/-! A versioned label may require entry inequalities. Validate
    their propagation on every edge, including every continuation
    of a call. An inequality introduced at a dispatch is required
    only on the true edge. -/
namespace Vive.C.Views
open Scalar (Expr Place)
open Counted (operand constant)

abbrev Claims := List (Nat × Nat)

namespace Bounded

def first (i j : Place) := Expr.binary .lt (operand i) (operand j)

def window (i j v : Place) (prior : Expr) :=
  let len := Tiling.extent v
  let from_ := operand i
  Expr.andAlso (.andAlso prior (.binary .le from_ len))
    (.binary .le (.binary .sub (operand j) from_) (.binary .div (.binary .sub len from_) (constant 1)))

structure Check where
  idx : Place
  limit : Place
  views : List Place
  deriving Repr

def Check.test (c : Check) := c.views.foldr (window c.idx c.limit) (first c.idx c.limit)

def Check.claims (c : Check) (vars : Vars) : Claims :=
  match word? vars c.limit with
  | none => []
  | some n => c.views.filterMap fun v => (view? vars v).map (·,n)

def propose : Expr → Option Check
  | .binary .lt (.load (.outer i)) (.load (.outer j)) => some ⟨i,j,[]⟩
  | .andAlso (.andAlso before (.binary .le _ (.load (.outer (.field v "len"))))) _ => do
    let c ← propose before
    return {c with views := v::c.views}
  | _ => none

def claims (b : Bounded) (vars : Vars) := (propose b.cond_).elim [] (·.claims vars)

end Bounded

def offered (vars : Vars) (dst : String) : Block → Claims
  | .capacity c => if dst == c.trip.yes then c.claims vars else []
  | .bounded b => if dst == b.edges.yes then b.claims vars else []
  | _ => []

structure Regions (w : Worker) where
  needs : String → Claims
  initial : needs w.entry = []
  flow : ∀ row ∈ w.blocks, ∀ dest ∈ row.2.targets, needs dest ⊆ needs row.1 ++ offered w.vars dest row.2

private def key (label : String) := match label.splitOn "_" with
  | [base,"ordered",_,_] => base ++ "_entry"
  | [_,"bounded",id] => "L" ++ id ++ "_entry"
  | _ => ""

private def empty (w : Worker) : Regions w := ⟨fun _ => [],rfl,by simp⟩

/-- Label suffixes suggest which inequalities to try. A malformed
    suggestion can only reduce the set of usable claims. -/
def Regions.inspect (w : Worker) : Regions w := Id.run do
  let rows := w.blocks.filterMap fun (l,b) => match b with
    | .capacity c => some (l,c.claims w.vars)
    | .bounded g => some (l,g.claims w.vars)
    | _ => none
  if rows.isEmpty then return empty w
  let needs := fun l => (rows.lookup (key l)).getD []
  if ok : needs w.entry = [] ∧ ∀ row ∈ w.blocks, ∀ dst ∈ row.2.targets,
      needs dst ⊆ needs row.1 ++ offered w.vars dst row.2 then return ⟨needs,ok.1,ok.2⟩
  return empty w

theorem Regions.next {w : Worker} (s : Regions w) (row : w.fetch l = some b) (edge : dst ∈ b.targets) :
    s.needs dst ⊆ s.needs l ++ offered w.vars dst b := by
  obtain ⟨_,_,items,_⟩ := List.lookup_eq_some_iff.mp row
  exact s.flow (l,b) (by rw [items]; simp) _ edge

theorem ordinaryOffer (ran : b.eval vars slots heap = some (.running u)) : offered vars dst b = [] := by
  cases b <;> first | rfl | cases ran

end Vive.C.Views
