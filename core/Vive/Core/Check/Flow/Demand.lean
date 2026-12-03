-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Routing

/-! A demand is the entry state or one child of a site's current
    expansion. A transient destination has at most one such demand. -/
namespace Vive.Core.Check.Flow

def ReachedTable (c : Config) (table : Arrivals) := ∀ pc v, table pc = some v → Reaches c pc

abbrev Issues (c : Config) (pc : Nat) (v : Payload) (edges : List Edge) :=
  Sent c pc (promote c c.code[pc]! v) c.code[pc]! edges

inductive Demand (c : Config) (seed : Payload) (t : Arrivals) : Edge → Prop where
  | entry : Demand c seed t (0,seed)
  | sent (at_ : t pc = some state) (send : Issues c pc state children) (here : x ∈ children) : Demand c seed t x

theorem Demand.reached (ok : ReachedTable c t) (need : Demand c seed t e) : Reaches c e.1 := by
  cases need with
  | entry => exact .entry
  | sent found send mem => exact .step (ok _ _ found) (send.target _ mem)

theorem Demand.unique (route : Routes c) (valid : ReachedTable c t) (x : Demand c seed t a)
    (y : Demand c seed t b) (same : a.1 = b.1) (transient : ¬retains c a.1) : a = b := by
  have one := route.single (x.reached valid) transient
  cases x with
  | entry =>
    cases y with
    | entry => rfl
    | sent found send mem =>
      have target := route.edge (send.target _ mem)
      rw [← same] at target
      exact (one.nonentry (route.valid (valid _ _ found)) target rfl).elim
  | @sent src value xs _ hx left member =>
    have source := valid _ _ hx
    have given := route.edge (left.target _ member)
    cases y with
    | entry => exact (one.nonentry (route.valid source) given same).elim
    | @sent dst other ys _ hy right membership =>
      have second := route.edge (right.target _ membership)
      rw [← same] at second
      have eq := one.source (route.valid source) (route.valid (valid _ _ hy)) given second
      subst dst
      have pair := Option.some.inj (hx.symm.trans hy)
      subst other
      rw [← left.unique right] at membership
      exact route.unique_edge one source left member membership rfl same.symm

theorem Demand.created (sent : Issues c pc v children) (need : Demand c seed (install t pc v) x) :
    x ∈ children ∨ Demand c seed t x := by
  cases need with
  | entry => exact .inr .entry
  | @sent i state edges _ found send here =>
    by_cases same : pc = i
    · subst i
      simp [install] at found
      subst state
      rw [sent.unique send]
      exact .inl here
    simp [install,same] at found
    exact .inr (.sent found send here)

theorem Demand.terminal (stop : targets c pc = []) (need : Demand c seed t x) :
    Demand c seed (install t pc v) x := by
  cases need with
  | entry => exact .entry
  | @sent i state edges _ found send here =>
    by_cases same : pc = i
    · subst i
      have target := send.target _ here
      rw [stop] at target
      contradiction
    exact .sent (by simp [install,same,found]) send here

end Vive.Core.Check.Flow
