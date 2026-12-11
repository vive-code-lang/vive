-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Graph
import Vive.Compiler.Correspondence.Selection.Layout

/-! Expand each source action once. A missing instance may stand for a
    dead call, but only if that PC stays unreachable in the assembled graph. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

def omittedAction : Action := ⟨[],.fault⟩

@[inline] private def resolve (omittable : Nat → Bool) (pc : Nat) : Option Action → Result Action
  | some a => .ok a
  | none => if omittable pc then .ok omittedAction else .error s!"unresolved source action {pc}"

def deadCall (raw : Array Instr) (pc : Nat) : Bool :=
  (raw[pc]? matches some (.step (.call ..) ..)) && Alignment.unreachable raw pc

def materialize (raw : Array Instr) (pc : Nat) := resolve (deadCall raw) pc

theorem materialize_omitted (h : materialize raw pc none = .ok a) :
    (raw[pc]? matches some (.step (.call ..) ..)) ∧ ¬ Alignment.Live raw pc := by
  simp only [materialize,resolve] at h
  split at h
  · obtain ⟨call,dead⟩ := Bool.and_eq_true_iff.mp ‹deadCall raw pc›
    exact ⟨call,Alignment.unreachable_sound dead⟩
  · contradiction

@[inline] def expand (xs : Array α) (read : Nat → α → Option Action) (omittable : Nat → Bool) :=
  xs.mapIdxM fun pc x => resolve omittable pc (read pc x)

private theorem resolve_ok (done : resolve omittable pc selected = .ok a) :
    a = selected.getD omittedAction := by
  cases selected <;> simp [resolve] at done
  · split at done <;> cases done
    rfl
  · exact done.symm

theorem expand_exact {xs : Array α} {read : Nat → α → Option Action} (run : expand xs read omittable = .ok steps) :
    steps = xs.mapIdx fun pc x => (read pc x).getD omittedAction := by
  let f := fun i x => resolve omittable i (read i x)
  let g := fun i x => (read i x).getD omittedAction
  have go {rest : List α} {acc : Array Action} {out : List Action}
      (ran : List.mapIdxM.go f rest acc = .ok out) :
      out = List.mapIdxM.go (m := Id) g rest acc := by
    induction rest generalizing acc with
    | nil => exact (Except.ok.inj ran).symm
    | cons x rest ih =>
      obtain ⟨v,found,more⟩ := Result.bind_ok ran
      rw [ih more,resolve_ok found]
      rfl
  have list : xs.toList.mapIdxM f = .ok steps.toList := by
    change xs.mapIdxM f = .ok steps at run
    rw [←Array.toList_mapIdxM,run]
    rfl
  apply Array.toList_inj.mp
  exact (go (acc := #[]) list).trans (Array.toList_mapIdxM (m:=Id) (xs:=xs) (f:=g)).symm

/-- Check reachability in the assembled graph, independently of
    the placement of prelude instructions. -/
def Implements (code : Array Instr) (pc : Nat) (action : Option Action) (can : Op → Bool := fun _ => true) : Prop :=
  match action with
  | some a => Sequence code pc a.last a.pre
  | none => Alignment.unreachable code pc can = true

theorem Implements.visited (h : Implements code pc a can) (live : Alignment.Live code pc can) :
    ∃ op, a = some op ∧ Sequence code pc op.last op.pre := by
  cases a with
  | some op => exact ⟨op,rfl,h⟩
  | none => exact False.elim (Alignment.unreachable_sound h live)

/-- Only faults can represent missing actions. An authored fault is valid
    even if it is reachable. -/
@[inline] private def present (code : Array Instr) (can : Op → Bool) (read : Nat → α → Option Action) (pc : Nat) (x : α) :=
  !(code[pc]? matches some .fault) || (read pc x).isSome || Alignment.unreachable code pc can

@[inline] def decideExpansion {xs : Array α} {read : Nat → α → Option Action} (made : expand xs read omittable = .ok steps)
    (layout_ : code = assemble steps) (can : Op → Bool := fun _ => true) :
    Decidable (Certification.Every xs fun pc x => Implements code pc (read pc x) can) :=
  decidable_of_iff (Certification.Every xs fun pc x => present code can read pc x) (by
    have exact_ {i x} (hit : xs[i]? = some x) :
        present code can read i x ↔ Implements code i (read i x) can := by
      have madeAt : steps[i]? = some ((read i x).getD omittedAction) := by
        rw [expand_exact made,Array.getElem?_mapIdx,hit]
        rfl
      have path := assemble_sequence madeAt
      rw [←layout_] at path
      cases selected : read i x with
      | none =>
        have fault : code[i]? = some .fault := by simpa [selected,omittedAction,Sequence] using path
        simp [present,Implements,selected,fault]
      | some a =>
        simp only [selected,Option.getD_some] at path
        simp [present,Implements,selected,path]
    exact ⟨fun h _ _ hit => (exact_ hit).mp (h hit),fun h _ _ hit => (exact_ hit).mpr (h hit)⟩)

end Vive.Compiler.Correspondence.Selection
