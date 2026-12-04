-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Storage

/-!
# Reading and updating an owner of word cells

Writes at a known index update the corresponding abstract
cell. Reads publish that cell when the machine succeeds.
The source may borrow the owner through a shared reference.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def operand (s : Store) (a : Arg) := ((argument s a).map Fact.word).getD .live

theorem Fits.operand (h : Fits s t) (read : readArg t a = .ok v) : Holds (Propagation.operand s a) (some (.word v)) := by
  unfold Propagation.operand
  cases k : argument s a
  · exact .live
  · cases h.known read k
    exact .word

private theorem writeMap (xs : Array UInt64) (i : Nat) (v : UInt64) :
    ofWords (xs.set! i v) = (ofWords xs).set! i (some (.word v)) := by
  simp [ofWords,Array.set!_eq_setIfInBounds]

private theorem fetch (xs : Array UInt64) (i : Nat) : (xs.toSubarray)[i]? = xs[i]? := by
  simp [Array.toSubarray,Subarray.size,getElem?_def]
  split
  · rename_i h
    change some (xs[0+i]'(by omega)) = some xs[i]
    simp
  · rfl

theorem loaded (block_ : block s src = some (.storage,fs)) (known : argument s idx = some pos) :
    Ensures s (.load dst src idx) (fun out => out.ok → Fits (s.set! dst fs[pos.toNat]!) out.slots) := by
  intro slots _ _ out fit raw yes
  obtain ⟨data,h,raw⟩ := Result.bind_ok raw
  obtain ⟨vs,rfl,ok⟩ := fit.words block_ h
  obtain ⟨i,read,raw⟩ := Result.bind_ok raw
  cases fit.known read known
  cases hit : vs[pos.toNat]? <;> simp only [fetch,hit] at raw <;> cases Except.ok.inj raw
  · contradiction
  · apply fit.set
    simpa [ofWords,getElem!_def,hit] using ok.at_ pos.toNat

private theorem absent (block_ : block s src = some (.storage,fs)) (known : argument s idx = some pos)
    (outside : fs.size ≤ pos.toNat) : Ensures s (.load dst src idx) (fun out => out.ok = false ∧ Fits s out.slots) := by
  intro _ _ _ _ fit raw
  obtain ⟨data,h,raw⟩ := Result.bind_ok raw
  obtain ⟨vs,rfl,ok⟩ := fit.words block_ h
  obtain ⟨i,read,raw⟩ := Result.bind_ok raw
  cases fit.known read known
  have len : fs.size = vs.size := by simpa [ofWords] using ok.size
  have miss : vs[pos.toNat]? = none := getElem?_neg _ _ (by omega)
  simp only [fetch,miss] at raw
  cases Except.ok.inj raw
  exact ⟨rfl,fit⟩

theorem stored (block_ : block s src = some (.storage,fs)) (known : argument s idx = some pos) :
    Ensures s (.store src idx val) (fun out => out.ok →
      Fits (s.set! src (.group .storage (fs.set! pos.toNat (operand s val)))) out.slots) := by
  intro slots _ _ out fit raw yes
  obtain ⟨v,h,raw⟩ := Result.bind_ok raw
  cases v <;> try contradiction
  rename_i id_ vs
  obtain ⟨_,sh,ok⟩ := fit.describe h block_
  cases Option.some.inj sh
  obtain ⟨i,read,raw⟩ := Result.bind_ok raw
  cases fit.known read known
  obtain ⟨w,got,raw⟩ := Result.bind_ok raw
  by_cases bad : pos.toNat ≥ vs.size <;> simp only [bad,↓reduceIte] at raw <;> cases Except.ok.inj raw
  · contradiction
  · apply fit.set
    apply (ok.set (fit.operand got) pos.toNat).group
    simp only [members,writeMap]

def owners : Reader
  | s,.load dst src idx => do
    let ⟨(.storage,fs),h⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    if miss : fs.size ≤ i.toNat then return certain s _ false s (absent h k miss)
    return success s _ (s.set! dst fs[i.toNat]!) (loaded h k)
  | s,.store src idx val => do
    let ⟨(.storage,fs),h⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    return success s _ (s.set! src (.group .storage (fs.set! i.toNat (operand s val)))) (stored h k)
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
