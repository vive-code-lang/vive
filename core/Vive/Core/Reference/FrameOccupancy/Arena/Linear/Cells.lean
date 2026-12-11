-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Granted

namespace Vive.Core.Reference.Ownership.Arena.Linear

variable {id : Nat} {s : Slots}

theorem Ledger.replace (h : Ledger (some (id,xs)) m f)
    (same : ∀ k, g (some id) k = expected (some (id,ys)) k) :
    Ledger (some (id,ys)) {m with arenas := m.arenas.insert id ys} g :=
  ⟨by intro i; by_cases eq : id = i <;> simp [Std.HashMap.getElem?_insert,eq,h.stores,known] <;> simp [Ne.symm eq],same⟩

private theorem cost_claim {xs : Cells} (claim : Destination.claim? xs i = some ys) (id : Nat) (k : Key) :
    expected (some (id,ys)) k = expected (some (id,xs)) k + unit (.ticket i) k := by
  cases k <;> try rfl
  case ticket j =>
    by_cases eq : i = j
    · subst j
      obtain ⟨before,after⟩ := Destination.reserved claim
      simp [expected,reserved,before,after,unit]
    · unfold Destination.claim? at claim
      split at claim <;> try contradiction
      cases Option.some.inj claim
      simp [expected,reserved,unit,eq]

private theorem cost_settle {xs : Cells} {i : Nat} (held : xs[i]? = some .reserved)
    (v : Option Value) (id : Nat) (k : Key) :
    expected (some (id,Destination.settle xs i v)) k + unit (.ticket i) k = expected (some (id,xs)) k := by
  cases k <;> try rfl
  case ticket j =>
    by_cases eq : i = j
    · subst j
      have inside := (Array.getElem?_eq_some_iff.mp held).1
      cases v <;> simp [expected,reserved,held,Destination.settle,inside,unit]
    · simp [expected,reserved,unit,eq,Destination.settle_other eq]

theorem Ledger.claim (h : Ledger (some (id,xs)) m (plus (count d s) outside_))
    (tok : Kind d dst .ticket) (room : dst < s.size) (spare : s[dst]! = none)
    (issue : Destination.claim? xs (w : UInt64).toNat = some ys) :
    Ledger (some (id,ys)) {m with arenas := m.arenas.insert id ys}
      (plus (count d (s.set! dst (.some (.word w)))) outside_) := by
  apply h.replace
  intro k
  have before := h.exact_ k
  have written := update tok.1 room (some (.word w)) (some id) k
  rw [cost_claim issue]
  change count d s (some id) k + outside_ (some id) k = _ at before
  simp only [plus,localCount,spare,tok.2,empty,charge,Option.isSome_some,↓reduceIte,Nat.add_zero] at written ⊢
  omega

theorem Ledger.settle (h : Ledger (some (id,xs)) m (plus (count d s) outside_))
    (tok : Kind d dst .ticket) (word : s[dst]! = some (.word w))
    (held : xs[w.toNat]? = some .reserved) (value : Option Value) :
    let ys := Destination.settle xs w.toNat value
    Ledger (some (id,ys)) {m with arenas := m.arenas.insert id ys}
      (plus (count d (s.set! dst none)) outside_) := by
  apply h.replace
  intro k
  have before := h.exact_ k
  have written := update tok.1 (inFrame word) none (some id) k
  have cost := cost_settle held value id k
  change count d s (some id) k + outside_ (some id) k = _ at before
  simp only [plus,localCount,word,tok.2,empty,charge,Option.isSome_some,↓reduceIte,Nat.add_zero] at written ⊢
  omega

private theorem fresh (id n : Nat) (k : Key) :
    expected (some (id,Array.replicate n .vacant)) k = unit .owner k := by
  cases k <;> try rfl
  case ticket i => by_cases h : i < n <;> simp [expected,reserved,h,unit]

theorem Ledger.prepare (h : Ledger stage m (plus (count d s) outside_)) (pool : Kind d dst .pool)
    (room : dst < s.size) (spare : ∀ j ∈ registers d, s[j]! = none) (alone : outside_ = nothing) (n : Nat) :
    let xs := Array.replicate n .vacant
    Ledger (some (m.nextArena,xs)) {m with nextArena := m.nextArena + 1, arenas := m.arenas.insert m.nextArena xs}
      (plus (count d (s.set! dst (.some (.opaque "destinations" m.nextArena)))) outside_) := by
  have closed := h.closed spare alone
  refine ⟨?_,fun k => ?_⟩
  · intro i
    by_cases eq : m.nextArena = i <;> simp [Std.HashMap.getElem?_insert,eq,h.stores,known,closed] <;> simp [Ne.symm eq]
  · have written := update pool.1 room (some (.opaque "destinations" m.nextArena)) (some m.nextArena) k
    simpa [current,plus,alone,nothing,localCount,spare _ pool.1,pool.2,vacant spare,charge,fresh] using written

theorem Ledger.finish (h : Ledger (some (id,xs)) m (plus (count d s) outside_))
    (spare : ∀ j ∈ registers d, some j ≠ some src → s[j]! = none)
    (away : dst ∉ registers d) (alone : outside_ = nothing) (v : Option Value) :
    Ledger none {m with arenas := m.arenas.erase id} (plus (count d ((s.set! src none).set! dst v)) outside_) := by
  refine ⟨?_,fun k => ?_⟩
  · intro i
    by_cases eq : id = i <;> simp [Std.HashMap.getElem?_erase,eq,h.stores,known] <;> simp [Ne.symm eq]
  · have no : ∀ j ∈ registers d, (s.set! src none)[j]! = none := by
      intro j member
      change (moveArgs s [src])[j]! = none
      rw [moveArgs_value]
      split <;> first | rfl | exact spare j member (by simp_all)
    simp only [plus,alone,nothing,expected,skip away,vacant no,Nat.add_zero]

end Vive.Core.Reference.Ownership.Arena.Linear
