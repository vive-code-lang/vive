-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Admission
import Vive.C.Objects.Machine.Extents

namespace Vive.C.Objects.Public
open Machine (Datum Bases extents)
abbrev Position := Nat × Storage
abbrev Values := Nat → Option Datum

def Pointer.fits (dst : Pointer) (t : Storage) (base : Bases) (m : Memory) :=
  (base dst.region).toNat + dst.offset.toNat < 2^64 ∧ (dst.address base).toNat % t.width = 0 ∧
    ∃ n, extents m dst.region = some n ∧ dst.offset.toNat+t.width ≤ n

/-- Little-endian publication into the object denoted by the
    caller's typed result pointer. -/
def Pointer.save (p : Pointer) (t : Storage) (raw : UInt64) (m : Memory) :=
  m.set! p.region (memcpy (encode t.width raw) m[p.region]! 0 p.offset.toNat t.width)

def store (base : Bases) (args : Arguments) (get : Values) (dest : Position) (m : Memory) := do
  let .result p ← args[dest.1]? | none
  let .number raw ← get dest.1 | none
  let n ← extents m p.region
  guard ((base p.region).toNat+p.offset.toNat < 2^64 && (p.address base).toNat % dest.2.width = 0 &&
    p.offset.toNat+dest.2.width ≤ n)
  return p.save dest.2 raw m

def publish (base : Bases) (args : Arguments) (get : Values) : List Position → Memory → Option Memory
  | [],m => some m
  | d::ds,m => (store base args get d m).bind (publish base args get ds)

def Writable (ds : List Position) (args : Arguments) (base : Bases) (heap : Memory) :=
  ∀ d ∈ ds, ∃ p, args[d.1]? = some (.result p) ∧ p.fits d.2 base heap

def Staged (ds : List Position) (get : Values) := ∀ d ∈ ds, ∃ w, get d.1 = some (.number w)

theorem Writable.at {args : Arguments} (ok : Writable ds args base heap) (same : extents final = extents heap) :
    Writable ds args base final := by
  unfold Writable Pointer.fits at *
  rwa [same]

variable {m : Memory} {t : Storage} {p : Pointer}

theorem Pointer.allocated (fit : p.fits t base m) :
    p.region < m.size ∧ p.offset.toNat + t.width ≤ m[p.region]!.size := by
  obtain ⟨_,_,n,hit,room⟩ := fit
  obtain ⟨v,region,rfl⟩ := Option.map_eq_some'.mp hit
  have bound := (Array.getElem?_eq_some_iff.mp region).1
  exact ⟨bound,by simpa [getElem!_def,region] using room⟩

theorem Pointer.saved (fit : p.fits t base m) : extents (p.save t val m) = extents m := by
  have bound := (Pointer.allocated fit).1
  exact Machine.extent_update (getElem?_pos m p.region bound) (by rw [memcpy_size,getElem!_pos m p.region bound])

theorem Pointer.stored (fit : p.fits t base m) (i : Nat) (hi : i < t.width) :
    (p.save t val m)[p.region]!.data[p.offset.toNat+i]? = some ((val >>> (8*i).toUInt64).toUInt8) := by
  obtain ⟨bound,room⟩ := (Pointer.allocated fit)
  have write : p.offset.toNat+i < m[p.region]!.size := by omega
  have read : 0+i < (encode t.width val).size := by simpa [encode]
  have dest : (p.save t val m)[p.region]! =
      memcpy (encode t.width val) m[p.region]! 0 p.offset.toNat t.width := by simp [Pointer.save,getElem!_def,bound]
  rw [dest,memcpy_in hi read write,Nat.zero_add,encode,buffer_byte hi]

def Pointer.covers (p : Pointer) (width r off : Nat) :=
  r = p.region ∧ p.offset.toNat ≤ off ∧ off < p.offset.toNat + width

theorem Pointer.outside {r off : Nat} (miss : ¬p.covers t.width r off) :
    (p.save t val m)[r]!.data[off]? = m[r]!.data[off]? := by
  by_cases eq : p.region = r
  · subst r
    by_cases ok : p.region < m.size
    · have dest : (p.save t val m)[p.region]! =
          memcpy (encode t.width val) m[p.region]! 0 p.offset.toNat t.width := by simp [Pointer.save,getElem!_def,ok]
      rw [dest,memcpy_out (fun h => miss ⟨rfl,h⟩)]
    · simp [Pointer.save,Array.set!_eq_setIfInBounds,Array.setIfInBounds,ok]
  · simp [Pointer.save,getElem!_def,eq]

theorem stored {dest : Position} {args : Arguments} {get : Values} (fit : p.fits dest.2 base m)
    (dst : args[dest.1]? = some (.result p)) (bits : get dest.1 = some (.number val)) :
    store base args get dest m = some (p.save dest.2 val m) := by
  obtain ⟨rep,align,_,region,room⟩ := fit
  simp only [Nat.reducePow] at rep
  simp [store,dst,bits,region,align,room,rep,guard]

/-- Every output destination is still allocated with the same
    extent after publishing any number of results. -/
theorem available {get : Values} (ok : Writable ds args base heap) (vals : Staged ds get) :
    ∃ final, publish base args get ds heap = some final ∧ extents final = extents heap := by
  induction ds generalizing heap with
  | nil => exact ⟨heap,rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨loc,ptr,fits⟩ := ok d (.head _)
    obtain ⟨val,v⟩ := vals d (.head _)
    have next := Pointer.saved (val := val) fits
    obtain ⟨heap',done,same⟩ := ih (fun i h => ok.at next i (.tail _ h)) (fun i h => vals i (.tail _ h))
    exact ⟨heap',by rw [publish,stored fits ptr v,Option.some_bind,done],same.trans next⟩

theorem publish_congr {f g : Values} (same : ∀ d ∈ ds, f d.1 = g d.1) :
    publish base args f ds = publish base args g ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have st : store base args f d = store base args g d := by unfold store; rw [same d (.head _)]
    funext m
    rw [publish,publish,st,ih (fun i h => same i (.tail _ h))]

end Vive.C.Objects.Public
