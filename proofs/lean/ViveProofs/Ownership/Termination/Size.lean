-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Loop
import ViveProofs.Ownership.Termination.Taking

/-!
# Decreasing size of a stored collection

The rank records the number of elements in a receiver. During
a visit, transfers can preserve that rank or decrease it. A
path that loses the rank can still exit to a settled site.
Every path returning to the header establishes strict descent.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination (Names)

inductive Change where
  | same | less | unknown
  deriving DecidableEq, BEq

def Change.holds (c : Change) (before after_ : Nat) :=
  match c with
  | .same => after_ = before
  | .less => after_ < before
  | .unknown => True

def Change.then_ : Change → Change → Change
  | .unknown, _ | _, .unknown => .unknown
  | .less, _ | _, .less => .less
  | .same, .same => .same

theorem Change.link {c d : Change} (h : c.holds a b) (k : d.holds b e) : (c.then_ d).holds a e := by
  cases c <;> cases d <;> simp_all [then_,holds]
  omega

abbrev Weight := Option Value → Nat

def usingSlot (weight : Weight) (slot : Nat) (s : Slots) := weight s[slot]!

structure Effects (g : Checked) (q : CheckedProc) (rank : Slots → Nat) (pc : Nat) where
  moves : List (Nat × Change)
  check : ∀ {s j t}, Turn g q pc s j t → ∃ c, (j,c) ∈ moves ∧ c.holds (rank s) (rank t)

def Effects.domain (rank : Slots → Nat) (table : (i : Nat) → Effects g q rank i) : Domain g q where
  State := Change
  rank := rank
  start := .same
  holds := fun c n s => c.holds n (rank s)
  init := fun _ => rfl
  next := fun i a => (table i).moves.map (fun (j,b) => (j,a.then_ b))
  step := by
    intro i j a s n t h turn
    obtain ⟨c,hit,less⟩ := (table i).check turn
    exact ⟨_,List.mem_map.mpr ⟨_,hit,rfl⟩,Change.link h less⟩
  done := fun a => decide (a = .less)
  less := by intro a _ _ ok h; cases of_decide_eq_true ok; exact h

def keeps (q : CheckedProc) (pc slot : Nat) :=
  match (q.code[pc]? : Option Instr) with
  | some (.step op ..) => ScalarInputs.untouched slot op
  | _ => true

theorem Turn.sameSlot (turn : Turn g q pc s j t) (ok : keeps q pc index) : t[index]! = s[index]! := by
  cases code : (q.code[pc]? : Option Instr) with
  | none => have := turn.present; simp [edges,code] at this
  | some ins =>
    cases ins with
    | step op y n => exact turn.kept code (by simpa [keeps,code] using ok)
    | ret | fault | jump =>
      cases turn with
      | jump => rfl
      | op site _ | refused site _ | reply site _ => simp [code] at site

def Effects.default_ (w : Weight) (slot : Nat) (q : CheckedProc) (i : Nat) : Effects g q (usingSlot w slot) i := Id.run do
  let c := if keeps q i slot then Change.same else .unknown
  return ⟨(edges q i).map (·,c),by
    intro _ j _ step
    refine ⟨c,List.mem_map.mpr ⟨_,step.present,rfl⟩,?_⟩
    by_cases same_ : keeps q i slot
    · simp [c,same_,Change.holds,usingSlot,step.sameSlot same_]
    · simp [c,same_,Change.holds]⟩

def Effects.split (y n : Nat) (h : ∀ {s dst t}, Turn g q i s dst t →
    (dst = y ∧ rank t < rank s) ∨ (dst = n ∧ t = s)) : Effects g q rank i :=
  ⟨[(y,.less),(n,.same)],by
    intro s dst t turn
    rcases h turn with ⟨rfl,less⟩ | ⟨rfl,rfl⟩
    · exact ⟨.less,by simp,less⟩
    · exact ⟨.same,by simp,rfl⟩⟩

def takes (q : CheckedProc) (slot i : Nat) : Effects g q (usingSlot count slot) i :=
  match site : (q.code[i]? : Option Instr) with
  | some (.step (.take buf item) y n) =>
    if fit : slot = buf ∧ buf ≠ item then
      .split y n (by intro _ _ _ turn; rw [fit.1]; exact turn.pop site fit.2)
    else .default_ _ slot q i
  | _ => .default_ _ slot q i

def falling (names : Names (Quiet g)) (q : CheckedProc) : Proposer g q := fun seen pc => do
  let some (.step (.take buf _) ..) := q.code[pc]? | none
  head names seen pc (Effects.domain _ (takes q buf))

end ViveProofs.Ownership.Termination
