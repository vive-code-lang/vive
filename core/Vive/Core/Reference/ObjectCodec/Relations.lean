-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Disjoint
import Vive.Core.Reference.ObjectCodec.Lens

namespace Vive.Core.Reference.ObjectCodec
variable {rs : List Record} {s t : ObjectShape} {base i j : Nat} {m : Memory} {data : ByteArray}
variable {a : Resolution rs outer left u s x} {b : Resolution rs outer right v t y}

private theorem extend {xs ys : List Nat} (yes : siblings xs ys) (more extra : List Nat) :
    siblings (xs ++ more) (ys ++ extra) := by
  induction xs generalizing ys with
  | nil => cases ys <;> contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [siblings, Bool.or_eq_true, List.cons_append] at yes ⊢
      exact yes.imp_right ih

private theorem peers (xs : List Nat) (diff : i ≠ j) : siblings (xs ++ [i]) (xs ++ [j]) := by
  induction xs <;> simp_all [siblings]

theorem Names.diverge (f : Names rs outer ns ks end_) (g : Names rs outer ms js next)
    (split_ : siblings ns ms) : siblings ks js := by
  induction f generalizing ms js next with
  | root => cases ms <;> contradiction
  | @field _ _ _ label i _ _ _ found pos path ih =>
    cases g with
    | root => contradiction
    | @field _ _ _ other j _ _ _ decl idx tail =>
      cases Option.some.inj (found.symm.trans decl)
      by_cases eq : i = j
      · subst j
        have same := (by_name pos).2.symm.trans (by_name idx).2
        rw [same] at split_
        simp [siblings] at split_ ⊢
        exact ih tail split_
      · simp [siblings,eq]

private theorem path (r : Route) (i : Nat) : r.indices i = r.fields ++ (if r.array then [i] else []) := by
  unfold Route.indices; split <;> simp

theorem Resolution.namesApart (a : Resolution rs outer left u s x) (b : Resolution rs outer right v t y)
    (separate : siblings u.path v.path) (i j : Nat) : siblings (x.indices i) (y.indices j) := by
  rw [path, path]
  exact extend (a.names.diverge b.names separate) _ _

theorem Resolution.itemsApart (a : Resolution rs outer left u s x) (first : i < u.count) (second : j < u.count)
    (different : i ≠ j) : siblings (x.indices i) (x.indices j) := by
  have arr : x.array := by
    cases flag : x.array
    · have := a.count flag; omega
    · rfl
  simpa [Route.indices, arr] using peers x.fields different

private theorem twice {x y : Value} (same : w.region = q.region) (bound : q.region < m.regions.size) :
    rewritten s (rewritten t m w j y) q i x =
      {m with regions := m.regions.set! q.region (writeObject s (writeObject t m.regions[q.region]! (address t w j) y) (address s q i) x)} := by
  simp [rewritten, same, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, bound]

/-- Writes through different member paths of one parent commute
    in the complete machine memory. The values can carry any bit
    pattern supported by their structural layouts. -/
theorem Focus.interchange (h : Focus a m q idx root) (b : Resolution rs outer right v t y)
    (first : i < u.count) (second : j < v.count) (split_ : siblings (x.indices i) (y.indices j))
    (l : Writable s fst) (r : Writable t snd) :
    let left := projection u q idx
    let right := projection v q idx
    rewritten s (rewritten t m right j snd) left i fst = rewritten t (rewritten s m left i fst) right j snd := by
  have same : v.parent = u.parent := Except.ok.inj (b.source.symm.trans a.source)
  have right := b.element second
  rw [same] at right
  have both := (a.element first).commute right h.layout split_ (room h.region h.value.1) l r
  let x := projection u q idx
  let y := projection v q idx
  have agree : y.region = x.region := rfl
  change rewritten s (rewritten t m y j snd) x i fst = rewritten t (rewritten s m x i fst) y j snd
  rw [twice agree h.region.1, twice agree.symm h.region.1]
  have ix : x.region = q.region := rfl
  have iy : y.region = q.region := rfl
  simp only [ix,iy,x,y, a.address, b.address, same, both]

theorem Focus.differentFields (h : Focus a m q idx root) (b : Resolution rs outer right v t y)
    (first : i < u.count) (second : j < v.count) (different : siblings u.path v.path)
    (l : Writable s fst) (r : Writable t snd) :
    let left := projection u q idx
    let right := projection v q idx
    rewritten s (rewritten t m right j snd) left i fst = rewritten t (rewritten s m left i fst) right j snd :=
  h.interchange b first second (a.namesApart b different i j) l r

theorem Focus.differentElements (h : Focus a m q idx root)
    (first : i < u.count) (second : j < u.count) (different : i ≠ j) (l : Writable s fst) (r : Writable s snd) :
    let view := projection u q idx
    rewritten s (rewritten s m view j snd) view i fst = rewritten s (rewritten s m view i fst) view j snd :=
  h.interchange a first second (a.itemsApart first second different) l r

end Vive.Core.Reference.ObjectCodec
