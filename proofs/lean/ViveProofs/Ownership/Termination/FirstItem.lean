-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.WordTurns

/-!
# The first insertion into a fresh positive-capacity buffer

A successful literal allocation publishes an empty buffer.
Its first insertion can only continue along the success
edge. The refusal branch of that insertion may contain a
cycle without affecting termination from the allocation.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination (Names)

namespace FirstItem

def Room (buf : Nat) (s : Slots) := ∀ {cap live}, readBuffer s buf = .ok (cap,live) → live.size < cap

private theorem empty (pos : 0 < n) (s : Slots) : Room i (s.set! i (some (.buffer n #[]))) := by
  intro cap live h
  have exists_ := (readCount h).1
  have bound : i < s.size := by simpa [Array.set!_eq_setIfInBounds] using exists_
  have hit : liveAt (s.set! i (some (.buffer n #[]))) i = .ok (.buffer n #[]) := by
    simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,bound]
  rw [readBuffer,hit] at h
  cases Except.ok.inj h
  exact pos

theorem created (pos : 0 < v.toNat)
    (site : q.code[pc]? = some (.step (.init i (.lit v)) y n)) (step : Turn g q pc s dst t) :
    dst = n ∨ dst = y ∧ Room i t := by
  obtain ⟨policy,m,_,ran,rfl,rfl⟩ := step.primitive site rfl
  obtain ⟨a,r,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj r
  cases h : Reference.request policy m v.toNat with
  | mk bit after_ =>
    simp only [h] at ran
    cases bit <;> cases Except.ok.inj ran
    · exact .inl rfl
    · exact .inr ⟨rfl,empty pos s⟩

theorem added (space : Room i s) (site : q.code[pc]? = some (.step (.put i x) y n)) (step : Turn g q pc s dst t) :
    dst = y := by
  obtain ⟨_,_,_,ran,rfl,rfl⟩ := step.primitive site rfl
  obtain ⟨⟨cap,live⟩,hit,ran⟩ := Result.bind_ok ran
  have free := space hit
  simp only [show ¬live.size ≥ cap by omega,↓reduceIte] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨v,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  rfl

def propose (names : Names (Quiet g)) (q : CheckedProc) : Proposer g q := fun seen pc => do
  let ⟨.step (.init i (.lit v)) next no,init⟩ ← q.code[pc]?.attach | none
  let ⟨.step (.put buf _) ok _,put⟩ ← q.code[next]?.attach | none
  if valid : v.toNat > 0 ∧ buf = i then
    let ⟨accepted⟩ ← seen.get? ok
    let ⟨refused⟩ ← seen.get? no
    let ⟨here⟩ ← (called names q pc).toOption
    let ⟨there⟩ ← (called names q next).toOption
    return ⟨by
      intro s
      apply stops here
      intro j t turn
      rcases created valid.1 init turn with rfl | ⟨rfl,room⟩
      · exact refused _
      · apply stops there
        intro k u step
        rw [valid.2] at put
        rw [added room put step]
        exact accepted _⟩
  none

end FirstItem

end ViveProofs.Ownership.Termination
