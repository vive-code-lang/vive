-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Selection.Views

/-! Recover the index, ordered arguments and three exits from
    the actual checked graph. The first target determines the
    candidate layout. Follow the successors of all its tests. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core
open Vive.Source (Dispatch)

def check (q : CheckedProc) (f : Flow) : Nat → List String → Nat → Bool
  | _, [], pc => pc == f.invalid
  | i, n::ns, pc =>
    match test? q.code[pc]? with
    | none => false
    | some t => t.tag == f.tag && t.value.toNat == i &&
        decide (arm? q.code[t.yes]? = some ⟨n,f.args,f.ok,f.err⟩) && check q f (i+1) ns t.no

theorem check_iff : check q f i names pc ↔ Chain q f i names pc := by
  constructor
  · intro h
    induction names generalizing pc i with
    | nil => obtain rfl := eq_of_beq h; exact .miss
    | cons n ns ih =>
      unfold check at h
      cases at_ : test? q.code[pc]? with
      | none => simp [at_] at h
      | some t =>
        simp only [at_,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
        obtain ⟨⟨⟨eq,ord⟩,arm⟩,next⟩ := h
        have cmp := test_iff.mp at_
        rw [eq] at cmp
        exact .target cmp ord (arm_iff.mp arm) (ih next)
  · intro h
    induction h with
    | miss => simp [check]
    | target cmp ordinal call _ ih =>
      obtain ⟨_,invokes⟩ := call
      simp [check,cmp,test?,invokes,arm?,ordinal,ih]

instance : Decidable (Layout q f d pc first) :=
  decidable_of_iff (jump? q.code[pc]? = some first ∧ Bound q f d ∧ check q f 0 d.targets first)
    ⟨fun ⟨j,b,c⟩ => ⟨jump_iff.mp j,b,check_iff.mp c⟩,fun h => ⟨jump_iff.mpr h.start,h.bound,check_iff.mpr h.targets⟩⟩

structure Route where
  flow : Flow
  first : Nat

def propose (q : CheckedProc) (d : Dispatch) (pc : Nat) : Option Route := do
  let first ← jump? q.code[pc]?
  let t ← test? q.code[first]?
  let a ← arm? q.code[t.yes]?
  let miss ← q.decl.labels.lookup (invalid d.transfer)
  return ⟨⟨t.tag,a.args,a.ok,a.err,miss⟩,first⟩

theorem Layout.proposed (h : Layout q f d pc first) : propose q d pc = some ⟨f,first⟩ := by
  have chain := h.targets
  unfold Dispatch.targets at chain
  cases chain with
  | target cmp _ call _ =>
    obtain ⟨_,at_⟩ := call
    simp [propose,h.start,jump?,cmp,test?,at_,arm?,h.bound.2.1]

def read (q : CheckedProc) (d : Dispatch) (pc : Nat) :=
  (propose q d pc).filter fun r => decide (Layout q r.flow d pc r.first)

theorem read_iff : read q d pc = some r ↔ Layout q r.flow d pc r.first := by
  constructor
  · unfold read
    cases h : propose q d pc with
    | none => simp
    | some route =>
      by_cases valid : Layout q route.flow d pc route.first <;> simp [Option.filter,valid]
      rintro rfl; exact valid
  · intro layout
    rw [read,layout.proposed]; simp [Option.filter,layout]

end ViveProofs.CoreSyntax.Dispatch.Selection
