-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Difference.Plan
import Vive.Core.Difference.Reference

/-! Prove a removed comparison from the difference between its
    two source operands. A literal contributes a constant offset
    from zero. Both directions use the existing SSA gap solver. -/
namespace Vive.Core.GapPlan
open Reference
open IR (WordRelation)

namespace Comparison
private def point : Arg → Analysis.Difference.Value × Nat
  | .reg i => (.word i,0)
  | .lit v => (.zero,v.toNat)

private def query (pc : Nat) (x y : Arg) (width : Nat) : Demand :=
  let a := point x
  let b := point y
  ⟨pc,b.1,a.1,a.2+width-b.2⟩

/-- Candidate witnesses are words appearing opposite the cursor in a
    comparison. The solver checks their difference at the addition. -/
private def limits (p : CheckedProc) (i : Nat) := p.code.foldl (init := []) fun xs op =>
  match op with
  | .step (.cmp _ (.reg a) (.reg b)) .. =>
    if i == a then xs.insert b else if i == b then xs.insert a else xs
  | _ => xs

private def room (p : CheckedProc) (pc i width : Nat) :=
  let keys := limits p i
  let ds := keys.map fun k => query pc (.reg i) (.reg k) width
  let proof := forSites p ds.toArray
  keys.any fun k => proof.proveGap pc (.word k) (.word i) width

/-- To prove `x + n ≤ limit`, use a word at least
    `max - limit + n` above `x`. -/
private def gap (plan : Plan p) (pc : Nat) (x y : Arg) (n : Nat) :=
  plan.proves (query pc x y n) || match x,y with
    | .reg i,.lit limit => room p pc i (UInt64.size - 1 - limit.toNat + n)
    | _,_ => false

private def check (plan : Plan p) (pc : Nat) (x y : Arg) (rel : WordRelation) :=
  let gap := gap plan pc
  match rel with
  | .less => gap x y 1
  | .atMost => gap x y 0
  | .equal => gap x y 0 && gap y x 0
  | .greater => gap y x 1
  | .atLeast => gap y x 0
  | .different => gap x y 1 || gap y x 1

def choose (plan : Plan p) (pc : Nat) (cmp : Cmp) (x y : Arg) :=
  if check plan pc x y (cmp.edge true) then some true
  else if check plan pc x y (cmp.edge false) then some false
  else none

def decideAt (p : CheckedProc) (pc : Nat) (cmp : Cmp) (x y : Arg) :=
  choose (forSites p #[query pc x y 1,query pc y x 1]) pc cmp x y

private theorem atPoint (read : readArg s x = .ok u) : values s (point x).1 + (point x).2 = u.toNat := by
  cases x with
  | reg _ => exact Range.seen read
  | lit _ => cases read; simp [point,values]

variable {p : CheckedProc} {t : Plan p} {x y : Arg} {a b : UInt64}
variable (trace : Analysis.Visit (RawStep p policy) start pc s) (l : readArg s x = .ok a) (r : readArg s y = .ok b)
include trace l r

omit l r in
private theorem cap (fit : room p pc i width) (read : readArg s (.reg i) = .ok u) : u.toNat + width < 2^64 := by
  let ds := (limits p i).map fun k => query pc (.reg i) (.reg k) width
  let plan := forSites p ds.toArray
  obtain ⟨k,_,used⟩ := List.any_eq_true.mp fit
  have le := plan.gap_on_visit trace used
  simp only [values,Range.seen read] at le
  exact Nat.lt_of_le_of_lt le (UInt64.toNat_lt _)

private theorem bound (e : gap t pc x y n) : a.toNat+n ≤ b.toNat := by
  rcases Bool.or_eq_true_iff.mp e with direct | larger
  · have h := t.gap_on_visit trace direct
    simp only [query] at h
    have := atPoint l
    have := atPoint r
    omega
  · split at larger <;> try contradiction
    cases r
    have h := cap trace larger l
    simp only [UInt64.size] at h
    omega

private theorem holds (ok : check t pc x y rel) : rel.holds a.toNat b.toNat := by
  have fwd {n} := bound (t := t) (n := n) trace l r
  have back {n} := bound (t := t) (n := n) trace r l
  cases rel
  · obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp ok
    exact Nat.le_antisymm (fwd h) (back j)
  · rcases Bool.or_eq_true_iff.mp ok with u | v
    · exact Nat.ne_of_lt (fwd u)
    · exact Nat.ne_of_gt (back v)
  · exact fwd ok
  · exact fwd ok
  · exact back ok
  · exact back ok

theorem decides (ok : choose t pc cmp x y = some take) : cmp.eval a b = take := by
  have h : check t pc x y (cmp.edge take) := by
    unfold choose at ok
    split at ok
    · cases ok; assumption
    split at ok <;> cases ok
    assumption
  have expected := holds trace l r h
  have actual := cmp.edge_sound a b
  cases cmp <;> cases take <;> cases u : IR.Cmp.eval _ a b <;>
    simp only [u,IR.Cmp.edge,WordRelation.holds] at expected actual <;> first | rfl | omega

def safe (p : CheckedProc) (pc : Nat) : Arg → Arg → Bool
  | .reg i,.lit v | .lit v,.reg i => room p pc i v.toNat
  | _,_ => false

theorem fits (ok : safe p pc x y) : a.toNat+b.toNat < 2^64 := by
  unfold safe at ok
  split at ok
  · cases r
    exact cap trace ok l
  · cases l
    rw [Nat.add_comm]
    exact cap trace ok r
  · contradiction
end Comparison
end Vive.Core.GapPlan
