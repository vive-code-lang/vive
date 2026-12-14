-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Chain

/-! Shifting a resident earlier along its own path preserves the chain
    invariant. A complete scan restores reachability and preserves all
    lookups of the table being repaired. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

variable {K : Type} {t : Table K} {x y : Pair K} {hole i : Nat}

private theorem old (ne : hole ≠ j) (live : (t.move i hole x).at? j = some y) : t.at? j = some y := by
  rw [Table.move,Table.put_ne ne] at live
  exact (Table.old_at live).1

variable [KeyForm K]

theorem Chain.shift [DecidableEq K] (c : Chain t b hole pos) (hit : t.at? i = some x)
    (cross : crosses t x.key hole i) : Chain (t.move i hole x) b i i := by
  have route := (c.condition hit).mp cross
  have lt := Table.inside hit
  have diff := Table.different hit c.empty
  have keep := Table.different hit c.start
  refine ⟨by simpa using c.layout,?_,c.unique.shift hit c.gap,by simpa using c.cut,?_,
    by simpa,Table.moved_from diff lt,keep,by simpa,Nat.le_refl _,?_,?_⟩
  · rw [Table.move_len hit c.gap c.empty,Table.capacity,Table.move_width]
    exact c.load
  · rw [Table.moved_ne keep c.distinct,c.start]
  · intro j y live
    rw [Table.move_width]
    by_cases here : hole = j
    · subst j
      rw [Table.moved c.gap] at live
      cases live
      exact route.1
    · exact c.home j _ (old here live)
  · intro j y live a alt path_
    simp only [Table.move_width] at alt path_ ⊢
    by_cases same : a = i
    · exact .inr ⟨same,by rw [←same]; exact path_.2⟩
    left
    by_cases there : hole = a
    · subst a; rw [Table.moved c.gap]; simp
    rw [Table.moved_ne (Ne.symm same) there]
    have protected_ (p : Pair K) (j : Nat) (atSlot : t.at? j = some p) (earlier : Path t.width b p.key j a) :
        t.at? a ≠ none := by
      rcases c.covered j p atSlot a alt earlier with safe | ⟨e,_⟩
      · exact safe
      · exact (there e.symm).elim
    by_cases here : hole = j
    · subst j
      rw [Table.moved c.gap] at live
      cases live
      exact protected_ x i hit ⟨path_.1,Nat.lt_trans path_.2 route.2⟩
    · exact protected_ y j (old here live) path_

structure End (K : Type := UInt64) where
  table : Table K
  hole : Nat

/-- A full circuit suffices, since the original vacancy at the cut is
    preserved. The result includes the final hole parameter of hm_close. -/
def sweep : Nat → Table K → Nat → Nat → End K
  | 0,t,hole,_ => ⟨t,hole⟩
  | fuel+1,t,hole,pos =>
    let i := following t pos
    match t.at? i with
    | none => ⟨t,hole⟩
    | some x =>
      if crosses t x.key hole i then sweep fuel (t.move i hole x) i i else sweep fuel t hole i

def repair (t : Table K) (hole : Nat) := sweep t.width t hole hole

def Enough (t : Table K) (b pos fuel : Nat) := t.width ≤ fuel + distance t.width b pos

theorem Chain.advance (c : Chain t b hole pos) (hit : t.at? (following t pos) = some x)
    (fuel : Enough t b pos (n+1)) : Enough t b (following t pos) n := by
  unfold Enough at *
  have := c.rank hit
  omega

theorem Chain.progress (c : Chain t b hole pos) (fuel : Enough t b pos n) : 0 < n := by
  have := distance_lt c.cut c.cursor
  unfold Enough at fuel
  omega

theorem Chain.sweep [DecidableEq K] (c : Chain t b hole pos) (fuel : Enough t b pos n) :
    Table.Equivalent t (sweep n t hole pos).table t.width := by
  induction n generalizing t hole pos with
  | zero => have := c.progress fuel; omega
  | succ n ih =>
    rw [Remove.sweep]
    cases h : t.at? (following t pos)
    · exact ⟨c.finish h,rfl,rfl,fun _ => rfl⟩
    rename_i x
    let i := following t pos
    have next := c.advance h fuel
    by_cases cross : crosses t x.key hole i
    · simp only [show crosses t x.key hole (following t pos) from cross,↓reduceIte]
      have done := ih (c.shift h cross) (by simpa [Enough] using next)
      exact ⟨done.valid,done.layout.trans (Table.move_width ..),done.count.trans (Table.move_len h c.gap c.empty),
        fun k => (done.lookup k).trans (c.unique.preserved h c.gap c.empty k)⟩
    · simp only [show ¬crosses t x.key hole (following t pos) from cross,↓reduceIte]
      exact ih (c.keep h cross) next

theorem Chain.repaired [DecidableEq K] (c : Chain t b hole hole) : Table.Equivalent t (repair t hole).table t.width :=
  c.sweep (Nat.le_add_right ..)

def erased (t : Table K) (i : Nat) := repair (t.put i none) i

theorem corrected [DecidableEq K] (v : t.Valid) (hit : t.at? i = some x) :
    Table.Equivalent (t.put i none) (erased t i).table t.width := by
  obtain ⟨_,chain⟩ := start v hit
  simpa [erased] using chain.repaired

end Remove

end Vive.Core.Reference.Library.WordMap
