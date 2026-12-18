-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Edge

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Strip

def code (test : String) : List Instr :=
  [.step (.call test [] [0, 1, 2, 4] []) 1 9,
   .step (.scalar 5 (.wordOfBool 4)) 2 2,
   .step (.cmp .lt (.lit 0) (.reg 5)) 3 9,
   .step (.len 6 0) 4 4,
   .step (.len 7 1) 5 5,
   .step (.bin .sub 6 (.reg 6) (.reg 7)) 6 6,
   .step (.select .eq 8 (.reg 2) (.lit 0) (.reg 7) (.lit 0)) 7 7,
   .step (.openSlice 3 0 (.reg 8) (.reg 6)) 8 9,
   .ret true,
   .ret false]

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  test : Target p
  body : Body q (code test.name) 5
  edge : Edge.Worker rs p test.proc ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Worker rs p q ty) := do
  let test ← target p q 0
  let body ← body? q (code test.name) 5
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
    apply Produces.returns
    refine Produces.start b (s := s) (n := 9) ?_ rfl
    refine At.call g.test (b.site 0) (·.put 4 (StructuralKeys.bit yes)) ran rfl
      (restore_set rfl) ?_
    refine At.write (b.site 1) 5 (StructuralKeys.bit yes) ?_ ?_
    · cases yes <;> rfl
    cases yes with
    | false =>
      refine At.test (b.site 2) false rfl ?_
      exact At.finish (b.site 9) (Edge.args v pat side none) rfl ⟨rfl,rfl,rfl⟩
    | true =>
      have fits := (matched.mp rfl).1
      have bound : side.remaining pat + (v.n-pat.n) ≤ v.n := by unfold Edge.remaining; split <;> omega
      refine At.test (b.site 2) true rfl ?_
      refine length (b.site 3) (v := v) rfl ?_
      refine length (b.site 4) (v := pat) rfl ?_
      refine At.bin (b.site 5) (Library.word_sub fits) rfl ?_
      refine Resident.choose (b.site 6) (x := side.tag) (v := 0) (i := pat.n) (j := 0) rfl rfl rfl rfl ?_
      refine interval (b.site 7) bound rfl rfl rfl ?_
      exact At.finish (b.site 8) (Edge.args v pat side (some (side.rest v pat))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,done⟩ := returns_
  exact ⟨fuel,yes,done,matched⟩

end Strip

end ViveProofs.Libraries.Slices
