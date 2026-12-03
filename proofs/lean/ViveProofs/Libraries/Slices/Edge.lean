-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

inductive Edge where
  | front
  | back
  deriving DecidableEq

namespace Edge

def tag : Edge → UInt64
  | .front => 0
  | .back => 1

def start (side : Edge) (v pat : View) := if side.tag = 0 then 0 else v.n - pat.n

def remaining (side : Edge) (pat : View) := if side.tag = 0 then pat.n else 0

def rest (side : Edge) (v pat : View) := v.range (side.remaining pat) (v.n-pat.n)

def Matching (side : Edge) (key : StructuralKeys.Plan) (v pat : View) (n : Nat) :=
  ∀ i, i < n → key.same (v.read (side.start v pat+i)) (pat.read i)

def Matches (side : Edge) (key : StructuralKeys.Plan) (v pat : View) := pat.n ≤ v.n ∧ side.Matching key v pat pat.n

theorem fits {side : Edge} (n : pat.n ≤ v.n) : side.start v pat + pat.n ≤ v.n := by unfold start; split <;> omega

theorem stream_iff {side : Edge} (valid : v.Valid k) (ok : pat.Valid k) :
    side.Matches k v pat ↔ pat.n ≤ v.n ∧ ∀ i, i < pat.n →
      k.stream (v.read (side.start v pat+i)) = k.stream (pat.read i) := by
  constructor
  · rintro ⟨le,each⟩
    have limit := fits (side := side) le
    exact ⟨le,fun i h => (StructuralKeys.Plan.stream_iff (valid _ (by omega)) (ok i h)).mpr (each i h)⟩
  · rintro ⟨le,each⟩
    have limit := fits (side := side) le
    exact ⟨le,fun i h => (StructuralKeys.Plan.stream_iff (valid _ (by omega)) (ok i h)).mp (each i h)⟩

def code (equal : String) : List Instr :=
  [.step (.len 7 0) 1 1,
   .step (.len 8 1) 2 2,
   .step (.cmp .le (.reg 8) (.reg 7)) 3 19,
   .step (.bin .sub 9 (.reg 7) (.reg 8)) 4 4,
   .step (.select .eq 9 (.reg 2) (.lit 0) (.lit 0) (.reg 9)) 5 5,
   .step (.set 10 (.lit 0)) 6 6,
   .step (.cmp .lt (.reg 10) (.reg 8)) 7 17,
   .step (.bin .add 11 (.reg 9) (.reg 10)) 8 8,
   .step (.borrowCell 4 0 (.reg 11)) 9 22,
   .step (.borrowCell 5 1 (.reg 10)) 10 21,
   .step (.set 6 (.lit 1)) 11 11,
   .step (.call equal [] [4, 5, 6] []) 12 12,
   .step (.drop 4) 13 13,
   .step (.drop 5) 14 14,
   .step (.cmp .eq (.reg 6) (.lit 0)) 19 15,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 16 16,
   .jump 6,
   .step (.set 3 (.lit 1)) 18 18,
   .ret true,
   .step (.set 3 (.lit 0)) 20 20,
   .ret true,
   .step (.drop 4) 22 22,
   .ret false]

abbrev Worker := Keyed .equality code 8
def inspect := Keyed.inspect .equality code 8 11

def args (v pat : View) (side : Edge) (out : Option Value) := #[v.slot,pat.slot,word side.tag,out]

private def start_ (v pat : View) (side : Edge) (s : Bank) := (((s.set 0 v.slot).set 1 pat.slot).put 2 side.tag).set 3 none

private def state (v pat : View) (side : Edge) (i : Nat) (s : Bank) :=
  ((((start_ v pat side s).set 7 (reg v.n)).set 8 (reg pat.n)).set 9 (reg (side.start v pat))).set 10 (reg i)

private def goal (v pat : View) (side : Edge) (key : StructuralKeys.Plan) (m : Memory) :=
  decision (args v pat side) m (side.Matches key v pat)

variable {v pat : View} {side : Edge} (g : Worker rs p q ty) (valid : v.Valid g.key) (ready : pat.Valid g.key)

private theorem absent (no : ¬side.Matches g.key v pat) (out : Prefix (args v pat side (word 0)) (packed 12 (Bank.put s 3 0))) :
    At p pol q 12 19 m s (goal v pat side g.key m) := by
  refine At.write (g.body.site 19) 3 0 ?_ ?_
  · simp [runOp,readArg,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  exact At.finish (g.body.site 20) (args v pat side (word 0)) out ⟨false,rfl,rfl,rfl,by simp [no]⟩

include valid ready in
private theorem loop (fits_ : pat.n ≤ v.n) (i : Nat) (low : i ≤ pat.n)
    (checked : side.Matching g.key v pat i) (s : Bank) :
    At p pol q 12 6 m (state v pat side i s) (goal v pat side g.key m) := by
  let b := g.body
  let first := side.start v pat
  refine At.lt (b.site 6) (Nat.lt_of_le_of_lt low pat.sized) pat.sized rfl rfl ?_ ?_
  · intro inside
    have limit : first+pat.n ≤ v.n := fits fits_
    have hit : first+i < v.n := by omega
    let x := v.read (first+i)
    let y := pat.read i
    refine At.compute (b.site 7) 11 (add first i) rfl ?_
    refine fetch (b.site 8) hit rfl rfl ?_
    refine fetch (b.site 9) inside rfl rfl ?_
    refine At.write (b.site 10) 6 1 rfl ?_
    refine g.invoke (b.site 11) (valid _ hit) (ready _ inside) rfl (fun _ => rfl) ?_
    intro r answer
    change r = StructuralKeys.bit (g.key.same x y) at answer
    refine Resident.dropRef (b.site 12) x rfl ?_
    refine Resident.dropRef (b.site 13) y rfl ?_
    refine At.zero (b.site 14) r rfl ?_ ?_
    · intro zero
      refine absent g ?_ rfl
      intro yes
      have eq : g.key.same x y := yes.2 i inside
      simp [answer,StructuralKeys.bit,eq] at zero
    · intro same
      have matched : g.key.same x y := by simpa [answer,StructuralKeys.bit] using same
      have done : side.Matching g.key v pat (i+1) := by
        intro j h
        by_cases last : j = i
        · subst j; exact matched
        · exact checked j (by omega)
      refine At.compute (b.site 15) 10 (inc i) rfl (At.jump (b.site 16) ?_)
      exact At.rebase (loop fits_ (i+1) inside done) rfl
  · intro hi
    have yes : side.Matches g.key v pat := ⟨fits_,fun j h => checked j (by omega)⟩
    refine At.write (b.site 17) 3 1 rfl ?_
    exact At.finish (b.site 18) (args v pat side (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [yes]⟩
termination_by pat.n-i

include valid ready in
theorem run (side : Edge) : Decides p pol q m (args v pat side) (side.Matches g.key v pat) := by
  apply decideResult
  let b := g.body
  refine Produces.start b (n := 12) (s := start_ v pat side Bank.empty) ?_ rfl
  refine length (b.site 0) (v := v) rfl ?_
  refine length (b.site 1) (v := pat) rfl ?_
  refine Resident.testLE (b.site 2) pat.sized v.sized rfl rfl ?_ ?_
  · intro bound
    refine At.compute (b.site 3) 9 (Library.word_sub bound) rfl ?_
    refine Resident.choose (b.site 4) (x := side.tag) (v := 0) (i := 0) (j := v.n-pat.n) rfl rfl rfl rfl ?_
    refine At.write (b.site 5) 10 0 rfl ?_
    exact At.rebase (loop (side := side) g valid ready bound 0 (Nat.zero_le _) (fun _ _ => by omega)) rfl
  · intro tooLong
    exact absent g (fun h => Nat.not_le_of_gt tooLong h.1) rfl

end Edge

end ViveProofs.Libraries.Slices
