-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Effects
import Vive.Compiler.Correspondence.Iteration.Order

/-! At the initializer read the evaluated lower and captured upper
    operands. At the test observe the body's actual index. At the
    increment observe the new word, including any possible wrap. -/
namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

def Range.mark (r : Range) (pc : Nat) (s : Slots) (ok : Bool) (t : Slots) : Option Mark :=
  if pc = r.seed then do
    let first ← (readArg s r.first).toOption
    let bound ← (readArg s (.reg r.limit)).toOption
    return .begin first.toNat bound.toNat
  else if pc = r.test then
    if ok then (readArg s (.reg r.index)).toOption.map fun i => .visit i.toNat
    else some .exhausted
  else if pc = r.advance then
    (readArg t (.reg r.index)).toOption.map fun i => .advance i.toNat
  else none

/-- A test can execute only if the captured upper bound contains a word.
    After entering the body, both words and the strict inequality are known. -/
def Range.tracks (r : Range) (phase : Phase) (s : Slots) (cursor : Cursor) : Prop :=
  match phase with
  | .outside => True
  | .ready => ∀ upper, readArg s (.reg r.limit) = .ok upper →
      ∃ i, readArg s (.reg r.index) = .ok i ∧ cursor = .test i.toNat upper.toNat
  | .running => ∃ i upper, readArg s (.reg r.index) = .ok i ∧
      readArg s (.reg r.limit) = .ok upper ∧ i < upper ∧ cursor = .inside i.toNat upper.toNat

variable {r : Range}

theorem Range.tracks_stable (inv : r.tracks phase s cursor)
    (step : Performs g dec policy s op sample ok t) (h : r.stable op) : r.tracks phase t cursor := by
  obtain ⟨index,bound⟩ := Bool.and_eq_true_iff.mp h
  cases phase <;> simp only [Range.tracks,stableWord step index,stableWord step bound] <;> exact inv

private theorem seed (first : readArg s r.first = .ok x) (inside : r.index < s.size)
    (apart : r.index ≠ r.limit) :
    let t := s.set! r.index (some (.word x))
    ∃ next, Chain cursor (r.mark r.seed s ok t).toList next ∧ r.tracks .ready t next := by
  simp only [Range.mark,↓reduceIte,first]
  cases hi : readArg s (.reg r.limit) with
  | error e =>
    refine ⟨cursor,.nil,?_⟩
    intro _ h
    rw [read_limit apart,hi] at h
    cases h
  | ok limit =>
    refine ⟨_,.cons .begin .nil,?_⟩
    intro b read
    rw [read_limit apart,hi] at read
    cases read
    exact ⟨x,read_index inside x,rfl⟩

private theorem test (later : r.test ≠ r.seed) (inv : r.tracks .ready s cursor)
    (left : readArg s (.reg r.index) = .ok i) (right : readArg s (.reg r.limit) = .ok b) :
    ∃ next, Chain cursor (r.mark r.test s (decide (i < b)) s).toList next ∧
      r.tracks (if i < b then .running else .outside) s next := by
  obtain ⟨_,held,rfl⟩ := inv b right
  cases Except.ok.inj (left.symm.trans held)
  simp only [Range.mark,later,↓reduceIte,left]
  by_cases yes : i < b
  · simp only [yes,decide_true,↓reduceIte]
    exact ⟨_,.cons (.visit (UInt64.lt_iff_toNat_lt.mp yes)) .nil,⟨i,b,left,right,yes,rfl⟩⟩
  · simp only [yes,decide_false,Bool.false_eq_true,↓reduceIte]
    have done : b.toNat ≤ i.toNat := by rw [UInt64.lt_iff_toNat_lt] at yes; omega
    exact ⟨_,.cons (.exhausted done) .nil,trivial⟩

private theorem advance (afterSeed : r.advance ≠ r.seed) (afterTest : r.advance ≠ r.test)
    (inv : r.tracks .running s cursor)
    (performed : Performs g dec policy s (.bin .add r.index (.reg r.index) (.lit 1)) sample ok t)
    (inside : r.index < s.size) (apart : r.index ≠ r.limit) :
    ∃ next, Chain cursor (r.mark r.advance s ok t).toList next ∧ r.tracks .ready t next := by
  obtain ⟨i,b,held,limit,before,rfl⟩ := inv
  rw [UInt64.lt_iff_toNat_lt] at before
  have inc : (i+1).toNat = i.toNat+1 := by
    rw [UInt64.toNat_add]
    have := b.toNat_lt
    change (i.toNat+1) % (2^64) = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [next_index performed held]
  simp only [Range.mark,afterSeed,afterTest,↓reduceIte,read_index inside,Except.toOption,Option.map,inc]
  refine ⟨_,.cons (.advance before) .nil,?_⟩
  intro b' h
  rw [read_limit apart,limit] at h
  cases h
  exact ⟨i+1,read_index inside (i+1),by rw [inc]⟩

theorem Valid.step {size : Nat} (valid : Valid r p size) (reached : r.reached p pc phase)
    (site : p.read pc = some (.step op yes no)) (width : s.size = size)
    (performed : Performs p.graph dec policy s op sample ok t) (inv : r.tracks phase s cursor) :
    ∃ next, Chain cursor (r.mark pc s ok t).toList next ∧ r.tracks (r.after pc op ok phase) t next := by
  have inside : r.index < s.size := width.symm ▸ valid.reserved.1
  have apart := valid.reserved.2.1
  have rule := valid.control pc phase reached
  unfold Range.control at rule
  unfold Range.after
  by_cases start : pc = r.seed
  · simp only [if_pos start,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,_,_⟩ := rule
    obtain ⟨x,read,rfl⟩ := set_index performed
    simp only [start,↓reduceIte]
    exact seed read inside apart
  by_cases guard : pc = r.test
  · simp only [if_neg start,if_pos guard,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,rfl,_,_⟩ := rule
    obtain ⟨i,b,x,y,rfl,rfl⟩ := test_index performed
    subst pc
    simp only [start,↓reduceIte,decide_eq_true_eq]
    exact test start inv x y
  by_cases add : pc = r.advance
  · simp only [if_neg start,if_neg guard,if_pos add,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,rfl,_,_⟩ := rule
    subst pc
    simp only [start,guard,↓reduceIte]
    exact advance start guard inv performed inside apart
  simp only [Range.mark,start,guard,add,↓reduceIte]
  refine ⟨cursor,.nil,?_⟩
  split
  · exact r.tracks_stable inv performed (by assumption)
  · trivial

end Vive.Compiler.Correspondence.Iteration
