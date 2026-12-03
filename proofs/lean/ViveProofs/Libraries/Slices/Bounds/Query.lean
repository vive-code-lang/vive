-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Bounds.Worker
import ViveProofs.Libraries.Slices.Parameter
import ViveProofs.Libraries.Slices.Contains

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Bounds

abbrev Named (side : Side) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :=
  Parameter.Wrapped side.limit p q (fun call_ => Worker rs p call_ ty)

def named? (side : Side) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    Option (Named side rs p q ty) :=
  Parameter.wrap side.limit p q fun t => inspect rs p t ty

theorem Named.run (g : Named side rs p q ty) (valid : v.Valid g.worker.key) (ready : g.worker.key.Ready x) :
    ∃ fuel pos, Returns p pol fuel (Machine.frame q (Contains.args v x none)) m true (Contains.args v x (reg pos)) m ∧
      Answer side g.worker.key v x pos := by
  obtain ⟨_,pos,ran,answer⟩ := Bounds.run g.worker valid ready side
  obtain ⟨fuel,out⟩ := g.forward (x := v.slot) (y := ref x) ran
  exact ⟨fuel,pos,out,answer⟩

end Bounds

namespace Binary

def code (lower compare : String) : List Instr :=
  [.step (.call lower [] [0, 1, 2] []) 1 12,
   .step (.len 5 0) 2 2,
   .step (.cmp .lt (.reg 2) (.reg 5)) 3 9,
   .step (.borrowCell 4 0 (.reg 2)) 4 11,
   .step (.set 3 (.lit 1)) 5 5,
   .step (.call compare [] [4, 1, 3] []) 6 6,
   .step (.select .eq 3 (.reg 3) (.lit 1) (.lit 1) (.lit 0)) 7 7,
   .step (.drop 4) 8 8,
   .ret true,
   .step (.set 3 (.lit 0)) 10 10,
   .ret true,
   .step (.drop 2) 12 12,
   .ret false]

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  lower : Target p
  bound : Bounds.Named .lower rs p lower.proc ty
  body : Body q (code lower.name bound.worker.helper.name) 2

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Worker rs p q ty) := do
  let lower ← target p q 0
  let bound ← Bounds.named? .lower rs p lower.proc ty
  let body ← body? q (code lower.name bound.worker.helper.name) 2
  return ⟨lower,bound,body.down⟩

abbrev Worker.key (g : Worker rs p q ty) := g.bound.worker.key

def args (v : View) (x : Value) (pos found : Option Value) := #[v.slot,ref x,pos,found]

structure Answer (key : StructuralKeys.Plan) (v : View) (x : Value) (pos : Nat) (found : Bool) : Prop where
  bound : Bounds.Answer .lower key v x pos
  tested : found = true ↔ pos < v.n ∧ key.same (v.read pos) x

/-- A sorted slice returns the first equal key or its insertion index.
    Equality here compares the selected key of a possibly owning record. -/
theorem Answer.first (h : Answer k v x pos found) (sorted : Sorted k.order v.read v.n) :
    ∀ i, i < v.n → k.same (v.read i) x → pos ≤ i := by
  intro i low same
  have before := h.bound.partition sorted i low
  have tie := (k.tied _ _).mp same
  exact Nat.le_of_not_gt (fun lt => before.mp lt tie.2)

theorem Answer.member_iff (h : Answer k v x pos found) (sorted : Sorted k.order v.read v.n) :
    found = true ↔ Contains.Member k v x := by
  constructor
  · exact fun hit => ⟨pos,h.tested.mp hit⟩
  · rintro ⟨i,low,same⟩
    have le := h.first sorted i low same
    have inside := Nat.lt_of_le_of_lt le low
    have before := h.bound.partition sorted pos inside
    have tie := (k.tied _ _).mp same
    have right : k.order.le x (v.read pos) := Classical.byContradiction fun no => Nat.lt_irrefl _ (before.mpr no)
    exact h.tested.mpr ⟨inside,(k.tied _ _).mpr ⟨k.order.trans (sorted pos i le low) tie.1,right⟩⟩

private def post (key : StructuralKeys.Plan) (v : View) (x : Value) (m : Memory) : Post := fun ok out t =>
  ∃ pos b, ok = true ∧ out = args v x (reg pos) (word (StructuralKeys.bit b)) ∧ t = m ∧ Answer key v x pos b

theorem run (g : Worker rs p q ty) (valid : v.Valid g.key) (ready : g.key.Ready x) :
    ∃ fuel pos found, Returns p pol fuel (Machine.frame q (args v x none none)) m true
      (args v x (reg pos) (word (StructuralKeys.bit found))) m ∧ Answer g.key v x pos found := by
  have out : Produces p pol (Machine.frame q (args v x none none)) m (post g.key v x m) := by
    let s := (Bank.empty.set 0 v.slot).set 1 (ref x)
    let b := g.body
    refine Produces.start b (s := s) (n := 6) ?_ rfl
    obtain ⟨_,i,ran,bound⟩ := Bounds.Named.run g.bound valid ready
    refine At.call g.lower (b.site 0) (·.set 2 (reg i)) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine length (b.site 1) (v := v) rfl ?_
    refine At.lt (b.site 2) (Nat.lt_of_le_of_lt bound.limit v.sized) v.sized rfl rfl ?_ ?_
    · intro inside
      refine fetch (b.site 3) inside rfl rfl ?_
      refine At.write (b.site 4) 3 1 rfl ?_
      refine g.bound.worker.invoke (b.site 5) (valid i inside) ready rfl (fun _ => rfl) ?_
      intro r answer
      refine At.selectEq (b.site 6) r 1 0 rfl rfl rfl (fun _ => rfl) ?_ ?_
      · intro eq
        have same : g.key.same (v.read i) x := answer.tied.mp eq
        refine Resident.dropRef (b.site 7) (v.read i) rfl ?_
        exact At.finish (b.site 8) (args v x (reg i) (word 1)) rfl ⟨i,true,rfl,rfl,rfl,bound,by simp [same,inside]⟩
      · intro diff
        have no : ¬g.key.same (v.read i) x := fun yes => diff (answer.tied.mpr yes)
        refine Resident.dropRef (b.site 7) (v.read i) rfl ?_
        exact At.finish (b.site 8) (args v x (reg i) (word 0)) rfl ⟨i,false,rfl,rfl,rfl,bound,by simp [no]⟩
    · intro none_
      refine At.write (b.site 9) 3 0 rfl ?_
      exact At.finish (b.site 10) (args v x (reg i) (word 0)) rfl ⟨i,false,rfl,rfl,rfl,bound,by simp [none_]⟩
  obtain ⟨fuel,_,_,_,ran,i,b,rfl,rfl,rfl,yes⟩ := out
  exact ⟨fuel,i,b,ran,yes⟩

end Binary

end ViveProofs.Libraries.Slices
