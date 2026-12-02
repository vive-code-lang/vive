-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Store
import Vive.Core.Reference.FrameOccupancy.Allocation

namespace Vive.Core.Reference.Ownership.Arena
open Destination

private theorem changed {id : Nat} (age : id < m.nextArena) (old : m.arenas[id]? = some xs)
    (moved : ∀ a : Asset, a.frame s + contents a xs = a.frame slots + contents a ys) :
    Step s m ⟨ok,slots,{m with arenas := m.arenas.insert id ys}⟩ := by
  refine ⟨Nat.le_refl _,fun a => ?_⟩
  have cost := update m age old ys (fun _ => contents a)
  have marker := update m age old ys (fun j _ => a.value (.opaque "destinations" j))
  have transfer := moved a
  change _ + a.released m + a.held m = _ + a.released m + a.held m
  dsimp only [pending,handles] at *
  omega

theorem fresh (room : dst < s.size) (free : s[dst]! = none)
    (allocated : Reference.request policy m n = (true,r)) :
    Step s m ⟨true,s.set! dst (some (.opaque "destinations" r.nextArena)),
      {r with arenas := r.arenas.insert r.nextArena (Array.replicate n .vacant), nextArena := r.nextArena + 1}⟩ := by
  obtain ⟨own,held,ids,log⟩ := requested allocated
  have untouched := unchanged_request allocated
  refine ⟨by simp [own],fun a => ?_⟩
  have issued := a.set s room (some (.opaque "destinations" r.nextArena))
  simp only [free,Asset.none,Asset.some,Nat.add_zero] at issued
  change _ + a.released m + a.held r = _ + a.released r + a.held m
  simp only [pending,handles,allocate,untouched.sum,contributes,issued]
  cases a <;> simp [Asset.released,Asset.held,Asset.quota,own,held,ids,log] <;> omega

theorem claim {id : Nat} (age : id < m.nextArena) (old : m.arenas[id]? = some xs)
    (hit : claim? xs i.toNat = some ys) (free : s[dst]! = none) :
    Step s m ⟨true,s.set! dst (some (.word i)),{m with arenas := m.arenas.insert id ys}⟩ := by
  apply changed age old
  intro a
  have eq := reserved hit
  have size := congrArg Array.size eq
  simp only [finish,Array.size_map] at size
  rw [a.replace (by simp [free]),contents,contents,eq,size]

theorem cancel {id : Nat} (age : id < m.nextArena) (old : m.arenas[id]? = some xs)
    (ticket : s[dst]! = some (.word i)) (claimed : xs[i.toNat]? = some .reserved) :
    Step s m ⟨true,s.set! dst none,{m with arenas := m.arenas.insert id (settle xs i.toNat none)}⟩ := by
  apply changed age old
  intro a
  rw [a.replace (by simp [ticket]),charge a claimed,Asset.none,Nat.add_zero]

theorem fill {id : Nat} (age : id < m.nextArena) (old : m.arenas[id]? = some xs)
    (ticket : s[dst]! = some (.word i)) (claimed : xs[i.toNat]? = some .reserved)
    (item : s[src]! = some v) (apart : dst ≠ src) :
    Step s m ⟨true,(s.set! dst none).set! src none,
      {m with arenas := m.arenas.insert id (settle xs i.toNat (some v))}⟩ := by
  apply changed age old
  intro a
  have keep : a.frame (s.set! dst none) = a.frame s := a.replace (by simp [ticket])
  have held : (s.set! dst none)[src]! = some v := by
    rw [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne apart,
      ←CallInventory.value_eq_join,item]
  have taken := a.set _ (inFrame held) none
  simp only [held,Asset.none,Asset.some,keep] at taken
  rw [charge a claimed,Asset.some]
  omega

theorem close {id : Nat} (age : id < m.nextArena) (old : m.arenas[id]? = some xs)
    (origin : s[src]! = some (.opaque "destinations" id)) (room : dst < s.size) (free : s[dst]! = none) :
    Step s m ⟨true,(s.set! src none).set! dst (some (.indexed count_ (finish xs))),
      {m with arenas := m.arenas.erase id}⟩ := by
  have apart : src ≠ dst := by rintro rfl; simp [free] at origin
  have to_ : (s.set! src none)[dst]! = none := by
    rw [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne apart,
      ←CallInventory.value_eq_join,free]
  refine ⟨Nat.le_refl _,fun a => ?_⟩
  have retired := a.set s (inFrame origin) none
  have indexed := a.set (s.set! src none) (i := dst) (by simpa using room) (some (.indexed count_ (finish xs)))
  have value : a.value (.indexed count_ (finish xs)) = contents a xs := by simp [contents,finish]
  simp only [origin,to_,Asset.some,Asset.none,value] at retired indexed
  have cost := remove m age old (fun _ => contents a)
  have marker := remove m age old (fun j _ => a.value (.opaque "destinations" j))
  change _ + a.released m + a.held m = _ + a.released m + a.held m
  dsimp only [pending,handles] at *
  omega

end Vive.Core.Reference.Ownership.Arena
