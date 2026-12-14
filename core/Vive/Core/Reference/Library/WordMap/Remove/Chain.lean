-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Circle
import Vive.Core.Reference.Library.WordMap.Remove.Move

/-! Fix a vacancy from before deletion as the origin of a linear ordering.
    Every resident lies at or after its home in this ordering. During
    repair, the moving hole can obstruct only an unvisited resident. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

variable {K : Type} [KeyForm K] {k : K} {t : Table K} {x : Pair K} {b hole pos : Nat}

def Ordered (n b : Nat) (k : K) (i : Nat) :=
  distance n b (KeyForm.home n k) ≤ distance n b i

def Path (n b : Nat) (k : K) (i j : Nat) :=
  distance n b (KeyForm.home n k) ≤ distance n b j ∧ distance n b j < distance n b i

theorem path (order : Ordered n b k i) (cut : b < n) (src : i < n) (dst : j < n) :
    distance n (KeyForm.home n k) j < distance n (KeyForm.home n k) i ↔ Path n b k i j :=
  interval cut (KeyForm.inside k (by omega)) src dst order

structure Chain (t : Table K) (b hole pos : Nat) : Prop where
  layout : Layout t.width
  load : t.len ≤ t.capacity
  unique : t.Unique
  cut : b < t.width
  start : t.at? b = none
  gap : hole < t.width
  empty : t.at? hole = none
  distinct : hole ≠ b
  cursor : pos < t.width
  order : distance t.width b hole ≤ distance t.width b pos
  home : ∀ i x, t.at? i = some x → Ordered t.width b x.key i
  covered : ∀ i x, t.at? i = some x → ∀ j < t.width, Path t.width b x.key i j →
    t.at? j ≠ none ∨ (j = hole ∧ distance t.width b pos < distance t.width b i)

private theorem ordered (h : t.Reachable) (lt : b < t.width) (vacancy : t.at? b = none)
    (hit : t.at? i = some x) : Ordered t.width b x.key i :=
  cut lt (KeyForm.inside _ (by omega)) (Table.inside hit) (Table.different hit vacancy)
    (fun early => h i x hit b lt early vacancy)

theorem startAt (v : t.Valid) (hit : t.at? i = some x) (lt : b < t.width) (vacancy : t.at? b = none) :
    Chain (t.put i none) b i i := by
  have le := Table.inside hit
  have diff := Table.different hit vacancy
  refine ⟨by simpa using v.layout,?_,v.unique.erase i,by simpa,by rw [Table.put_ne diff,vacancy],
    by simpa,Table.put_hit le,diff,by simpa,Nat.le_refl _,?_,?_⟩
  · rw [Table.capacity,Table.put_width]
    have cnt := Table.erase_len hit
    have load : t.len ≤ room t.width := v.load
    omega
  · intro j y got
    rw [Table.put_width]
    exact ordered v.reachable lt vacancy (Table.old_at got).1
  · intro j y got a ok p
    simp only [Table.put_width] at p ok ⊢
    by_cases eq : i = a
    · subst a; exact .inr ⟨rfl,p.2⟩
    · left
      rw [Table.put_ne eq]
      have old := (Table.old_at got).1
      have lin := ordered v.reachable lt vacancy old
      exact v.reachable j y old _ ok ((path lin lt (Table.inside old) ok).mpr p)

theorem start (v : t.Valid) (hit : t.at? i = some x) : ∃ b, Chain (t.put i none) b i i := by
  have le := Table.inside hit
  obtain ⟨b,lt,vacancy⟩ := v.vacancy (by omega)
  exact ⟨b,startAt v hit lt vacancy⟩

def following (t : Table K) (pos : Nat) := next t.width pos
def crosses (t : Table K) (k : K) (hole i : Nat) := t.dist k hole < t.dist k i
instance (t : Table K) (k : K) (hole i : Nat) : Decidable (crosses t k hole i) :=
  inferInstanceAs (Decidable (_ < _))

namespace Chain

theorem rank (c : Chain t b hole pos) (hit : t.at? (following t pos) = some x) :
    distance t.width b (following t pos) = distance t.width b pos + 1 :=
  before_end c.cut c.cursor (Table.different hit c.start)

theorem condition (c : Chain t b hole pos) (hit : t.at? j = some x) :
    crosses t x.key hole j ↔ Path t.width b x.key j hole :=
  path (c.home _ _ hit) c.cut (Table.inside hit) c.gap

theorem keep (c : Chain t b hole pos) (hit : t.at? (following t pos) = some x)
    (skip : ¬crosses t x.key hole (following t pos)) : Chain t b hole (following t pos) := by
  have lt := Table.inside hit
  have step := c.rank hit
  have prev := c.order
  refine { c with cursor := lt, order := by omega, covered := ?_ }
  intro i y live j jlt route
  rcases c.covered i y live j jlt route with ok | ⟨e,after_⟩
  · exact .inl ok
  subst j
  refine .inr ⟨rfl,?_⟩
  by_cases same : distance t.width b (following t pos) = distance t.width b i
  · have eq := rank_inj c.cut lt (Table.inside live) same
    subst i
    cases hit.symm.trans live
    exact (skip ((c.condition hit).mpr route)).elim
  · omega

theorem finish (c : Chain t b hole pos) (done : t.at? (following t pos) = none) : t.Valid := by
  refine ⟨c.layout,c.load,c.unique,?_⟩
  intro i y live j jlt earlier
  have ilt := Table.inside live
  have route := (path (c.home i y live) c.cut ilt jlt).mp earlier
  rcases c.covered i y live j jlt route with ok | ⟨e,after_⟩
  · exact ok
  subst j
  let a := following t pos
  have lt : a < t.width := next_lt c.cursor
  have stop := distance_lt c.cut ilt
  have step : distance t.width b a = distance t.width b pos+1 := lower c.cut c.cursor (by omega)
  have ne : distance t.width b a ≠ distance t.width b i :=
    fun e => (Table.different live done).symm (rank_inj c.cut lt ilt e)
  have prev := c.order
  have before_ := route.1
  have blocked : Path t.width b y.key i a := ⟨by omega,by omega⟩
  rcases c.covered i y live a lt blocked with present | ⟨eq,_⟩
  · exact (present done).elim
  · rw [eq] at step; omega

end Chain

end Remove

end Vive.Core.Reference.Library.WordMap
