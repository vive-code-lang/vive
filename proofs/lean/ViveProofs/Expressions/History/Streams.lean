-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Replay

/-! An execution emits at most one receipt in each transition. Its
    history keeps precisely the emitted receipts in order, with
    arbitrary gaps between them. A tape can be finite even when
    the underlying execution is infinite. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

abbrev Marked (α : Type u) (δ : Type) := α → Option δ → α → Prop

structure Run (step : Marked α δ) (first : α) where
  state : Nat → α
  marks : Tape δ
  start : state 0 = first
  move : ∀ i, step (state i) (marks i) (state (i+1))

variable {step : Marked α δ}

def Matches (marks tape : Tape δ) := ∀ i, Allowed tape (count marks i) (marks i)

def Uses (step : Marked α δ) (x : α) (tape : Tape δ) := ∃ r : Run step x, Records r.marks tape

def Can (step : Marked α δ) (x : α) (tape : Tape δ) := ∃ r : Run step x, Matches r.marks tape

def raw (step : Marked α δ) (x y : α) := ∃ e, step x e y

theorem emitted : Infinite (raw step) x ↔ ∃ tape, Uses step x tape := by
  constructor
  · rintro ⟨v,h,go⟩
    let r : Run step x := ⟨v,fun i => (go i).choose,h,fun i => (go i).choose_spec⟩
    obtain ⟨t,ok⟩ := Progress.select_log r.marks
    exact ⟨t,r,ok⟩
  · rintro ⟨_,r,_⟩
    exact ⟨r.state,r.start,fun i => ⟨_,r.move i⟩⟩

def plays (step : Marked α δ) (tape : Tape δ) (x y : α × Nat) :=
  ∃ e, step x.1 e y.1 ∧ Allowed tape x.2 e ∧ y.2 = bump x.2 e

def Run.at (r : Run step x) (i : Nat) := (r.state i,count r.marks i)

theorem Run.transition (r : Run step x) (ok : Matches r.marks tape) (i : Nat) :
    plays step tape (r.at i) (r.at (i+1)) := ⟨_,r.move i,ok i,rfl⟩

theorem can_iff : Can step x tape ↔ Infinite (plays step tape) (x,0) := by
  constructor
  · rintro ⟨r,match_⟩
    exact ⟨r.at,Prod.ext r.start rfl,r.transition match_⟩
  · rintro ⟨run,begin_,next⟩
    let mark := fun i => (next i).choose
    have count_eq (i : Nat) : count mark i = (run i).2 := by
      induction i with
      | zero => rw [begin_]; rfl
      | succ i ih => rw [count,ih]; exact (next i).choose_spec.2.2.symm
    refine ⟨⟨(run · |>.1),mark,congrArg Prod.fst begin_,fun i => (next i).choose_spec.1⟩,?_⟩
    intro i
    change Allowed tape (count mark i) (mark i)
    rw [count_eq]
    exact (next i).choose_spec.2.1

def cut (t : Tape δ) (n k : Nat) := if k < n then t k else none

private theorem before (h : Allowed (cut tape n) i item) (yes : item.isSome) : i < n := by
  have eq := h yes
  apply Classical.byContradiction
  intro late
  rw [cut,if_neg late] at eq
  cases eq; cases yes

private theorem Matches.extended (h : Matches marks (cut tape n)) : Matches marks tape := by
  intro i yes
  simpa [cut,before (h i) yes] using h i yes

private theorem Matches.limited (h : Matches marks (cut tape n)) (i : Nat) : count marks i ≤ n := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases e : (marks i).isSome
    · have lt := before (h i) e
      simp [count,bump,e]; omega
    · simpa [count,bump,e] using ih

private theorem Matches.shorter (h : Matches marks tape) (bound : ∀ i, count marks i ≤ n) : Matches marks (cut tape n) := by
  intro i yes
  have hi := bound (i+1)
  simp [count,bump,yes] at hi
  have lt : count marks i < n := by omega
  simpa [cut,lt] using h i yes

def Unique (s : α → α → Prop) := ∀ {x y z}, s x y → s x z → y = z

private theorem Unique.same {u v : Run step x} (h : Unique (plays step tape)) (a : Matches u.marks tape)
    (b : Matches v.marks tape) (i : Nat) : u.at i = v.at i := by
  induction i with
  | zero => exact Prod.ext (u.start.trans v.start.symm) rfl
  | succ i ih =>
    have move := u.transition a i
    rw [ih] at move
    exact h move (v.transition b i)

def Minimal (diverges : Tape δ → Prop) (t : Tape δ) :=
  diverges t ∧ ∀ i, (t i).isSome → ¬diverges (cut t i)

theorem consumed (unique : Unique (plays step tape)) : Uses step x tape ↔ Minimal (Can step x) tape := by
  constructor
  · rintro ⟨r,ok⟩
    refine ⟨⟨r,ok.placed⟩,?_⟩
    rintro i seen ⟨v,allowed⟩
    obtain ⟨n,high⟩ := ok.used i seen
    have eq : count r.marks n = count v.marks n := congrArg Prod.snd (unique.same ok.placed allowed.extended n)
    have low := allowed.limited n
    omega
  · rintro ⟨⟨r,placed⟩,precise⟩
    refine ⟨r,placed,?_⟩
    intro i seen
    apply Classical.byContradiction
    intro lost
    have bound : ∀ n, count r.marks n ≤ i := by simpa using lost
    exact precise i seen ⟨r,placed.shorter bound⟩

theorem Minimal.transfer (h : ∀ t, a t ↔ b t) : Minimal a tape ↔ Minimal b tape := by
  unfold Minimal; simp only [h]

end ViveProofs.Expressions.History
