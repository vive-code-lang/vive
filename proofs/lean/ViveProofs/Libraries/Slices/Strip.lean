-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Edge

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Strip

def code (test : String) : List Instr :=
  [.step (.call test [] [0, 1, 2, 4] []) 1 8,
   .step (.cmp .eq (.reg 4) (.lit 1)) 2 8,
   .step (.len 5 0) 3 3,
   .step (.len 6 1) 4 4,
   .step (.bin .sub 5 (.reg 5) (.reg 6)) 5 5,
   .step (.select .eq 7 (.reg 2) (.lit 0) (.reg 6) (.lit 0)) 6 6,
   .step (.openSlice 3 0 (.reg 7) (.reg 5)) 7 8,
   .ret true,
   .ret false]

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  test : Target p
  body : Body q (code test.name) 4
  edge : Edge.Worker rs p test.proc ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Worker rs p q ty) := do
  let test ← target p q 0
  let body ← body? q (code test.name) 4
  let edge ← Edge.inspect rs p test.proc ty
  return ⟨test,body.down,edge⟩

def result (v pat : View) (side : Edge) (yes : Bool) := if yes then some (side.rest v pat) else none

def Strips (v pat : View) (side : Edge) (key : StructuralKeys.Plan) (p : Checked) (pol : RunPolicy)
    (q : CheckedProc) (m : Memory) (fields : Option Value → Slots) :=
  ∃ fuel b, Returns p pol fuel (Machine.frame q (fields none)) m b (fields (result v pat side b)) m ∧
    (b = true ↔ side.Matches key v pat)

variable {v pat : View}

theorem run (g : Worker rs p q ty) (valid : v.Valid g.edge.key) (ok : pat.Valid g.edge.key) (side : Edge) :
    Strips v pat side g.edge.key p pol q m (Edge.args v pat side) := by
  obtain ⟨_,yes,ran,matched⟩ := Edge.run (pol := pol) (m := m) g.edge valid ok side
  have returns_ : ∃ fuel, Returns p pol fuel (Machine.frame q (Edge.args v pat side none)) m yes
      (Edge.args v pat side (result v pat side yes)) m := by
    let s := ((Bank.empty.set 0 v.slot).set 1 pat.slot).put 2 side.tag
    let b := g.body
    apply StructuralKeys.Owned.returns
    refine Produces.start b (s := s) (n := 8) ?_ rfl
    refine At.call g.test (b.site 0) (·.put 4 (StructuralKeys.bit yes)) ran rfl (by exact Nat.le_refl 4)
      (restore_set (by simp) rfl) ?_
    cases yes with
    | false =>
      refine At.test (b.site 1) false rfl ?_
      exact At.finish (b.site 8) (Edge.args v pat side none) rfl ⟨rfl,rfl,rfl⟩
    | true =>
      have fits := (matched.mp rfl).1
      have bound : side.remaining pat + (v.n-pat.n) ≤ v.n := by unfold Edge.remaining; split <;> omega
      refine At.test (b.site 1) true rfl ?_
      refine length (b.site 2) (v := v) rfl ?_
      refine length (b.site 3) (v := pat) rfl ?_
      refine At.compute (b.site 4) 5 (Library.word_sub fits) rfl ?_
      refine Resident.choose (b.site 5) (x := side.tag) (v := 0) (i := pat.n) (j := 0) rfl rfl rfl rfl ?_
      refine interval (b.site 6) bound rfl rfl rfl ?_
      exact At.finish (b.site 7) (Edge.args v pat side (some (side.rest v pat))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,done⟩ := returns_
  exact ⟨fuel,yes,done,matched⟩

end Strip

end ViveProofs.Libraries.Slices
