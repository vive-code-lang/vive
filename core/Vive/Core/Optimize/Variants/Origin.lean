-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Variants.Path

/-! Recover the producing slot and its solved mask from the actual
    decision vector, including after other slots are installed. -/
namespace Vive.Core.Optimizer.Variants
open Reference

def Origin (records : List Record) (q : CheckedProc) (i pc tag : Nat) (take : Bool) :=
  ∃ n table possible, alternatives? records q i = some n ∧ solve q i n = some table ∧
    table[pc]?.join = some possible ∧ predict possible tag = some take

def Justified (records : List Record) (q : CheckedProc) (out : Array (Option Bool)) :=
  ∀ {pc take i tag fs b y n}, q.code[pc]? = some (.step (.caseOf i tag fs b) y n) →
    out[pc]?.join = some take → Origin records q i pc tag take

theorem installed (h : Justified rs q out) : Justified rs q (install rs q out k) := by
  intro pc take i t fs b y n site sel
  unfold install at sel
  split at sel
  · exact h site sel
  rename_i table found
  rw [Array.getElem?_mapIdx] at sel
  cases prev : out[pc]? <;> rw [prev] at sel <;> try contradiction
  cases pick : choice q k table pc
  · apply h site
    simpa [prev,pick] using sel
  obtain ⟨count,decl,have_⟩ := Option.bind_eq_some.mp found
  simp [pick] at sel
  cases sel
  simp only [choice,site] at pick
  by_cases same : i = k
  · subst k
    simp [guard] at pick
    obtain ⟨_,at_,proof⟩ := Option.bind_eq_some.mp pick
    exact ⟨count,table,_,decl,have_,at_,proof⟩
  · simp [guard,same] at pick; contradiction

private theorem folded (is_ : List Nat) (h : Justified rs q out) :
    Justified rs q (is_.foldl (install rs q) out) := by
  induction is_ generalizing out with
  | nil => exact h
  | cons k ks ih => exact ih (installed h)

theorem issued (rs : List Record) (q : CheckedProc) : Justified rs q (decisions rs q) := by
  simp only [decisions]
  split
  · intro pc _ _ _ _ _ _ _ _ hit
    simp at hit
  apply folded
  intro pc _ _ _ _ _ _ _ _ hit
  simp [Array.getElem?_replicate] at hit
  split at hit <;> contradiction

theorem decided (hit : Origin rs q i pc t take)
    (shape : ∀ n, alternatives? rs q i = some n → WellFormed p policy grant q start i n)
    (path : Provider.History p policy grant q start pc s)
    (read : active s i = some value) : (value == t) = take := by
  obtain ⟨n,_,_,alt,solved,at_,use_⟩ := hit
  have well := shape n alt
  obtain ⟨_,found,known⟩ := reached solved (projected path well) (well _ _ .entry)
  cases Option.some.inj (at_.symm.trans found)
  exact predicted use_ (known _ read)

end Vive.Core.Optimizer.Variants
