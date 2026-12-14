-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Transfers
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
  [.step (.call lower [] [0, 1, 2] []) 1 11,
   .step (.len 4 0) 2 2,
   .step (.cmp .le (.reg 4) (.reg 2)) 3 5,
   .step (.set 3 (.lit 0)) 4 4,
   .ret true,
   .step (.borrowCell 5 0 (.reg 2)) 6 10,
   .step (.set 3 (.lit 1)) 7 7,
   .step (.call compare [] [5, 1, 3] []) 12 12,
   .step (.select .eq 3 (.reg 3) (.lit 1) (.lit 1) (.lit 0)) 9 9,
   .ret true,
   .step (.drop 2) 11 11,
   .ret false,
   .step (.endLoans [5]) 8 8]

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

abbrev Answer (key : StructuralKeys.Plan) (v : View) := Bounds.Match key v.read v.n

/-- A sorted slice returns the first equal key or its insertion index.
    Equality here compares the selected key of a possibly owning record. -/
theorem Answer.first (h : Answer k v x pos found) (sorted : Sorted k.order v.read v.n) :
    ∀ i, i < v.n → k.same (v.read i) x → pos ≤ i := Bounds.Match.first h sorted

theorem Answer.member_iff (h : Answer k v x pos found) (sorted : Sorted k.order v.read v.n) :
    found = true ↔ Contains.Member k v x := Bounds.Match.member_iff h sorted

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
    refine At.call g.lower (b.site 0) (·.set 2 (reg i)) ran rfl (restore_set rfl) ?_
    refine length (b.site 1) (v := v) rfl ?_
    refine Resident.testLE (b.site 2) v.sized (Nat.lt_of_le_of_lt bound.limit v.sized) rfl rfl ?_ ?_
    · intro end_
      refine At.set (b.site 3) 0 rfl ?_
      exact At.finish (b.site 4) (args v x (reg i) (word 0)) rfl ⟨i,false,rfl,rfl,rfl,bound,by simp [Nat.not_lt.mpr end_]⟩
    · intro inside
      refine fetch (b.site 5) inside rfl rfl ?_
      refine At.set (b.site 6) 1 rfl ?_
      refine g.bound.worker.invoke (b.site 7) (valid i inside) ready rfl (fun _ => rfl) ?_
      intro r answer
      refine At.clear (b.site 12) 5 rfl ?_
      refine At.selectEq (b.site 8) r 1 0 rfl rfl rfl ?_ ?_
      · intro eq
        have same : g.key.same (v.read i) x := answer.tied.mp eq
        exact At.finish (b.site 9) (args v x (reg i) (word 1)) rfl ⟨i,true,rfl,rfl,rfl,bound,by simp [same,inside]⟩
      · intro diff
        have no : ¬g.key.same (v.read i) x := fun yes => diff (answer.tied.mpr yes)
        exact At.finish (b.site 9) (args v x (reg i) (word 0)) rfl ⟨i,false,rfl,rfl,rfl,bound,by simp [no]⟩
  obtain ⟨fuel,_,_,_,ran,i,b,rfl,rfl,rfl,yes⟩ := out
  exact ⟨fuel,i,b,ran,yes⟩

end Binary

end ViveProofs.Libraries.Slices
