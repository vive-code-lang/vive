-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Cells

/-!
# Taking and restoring a sparse entry

A successful take vacates precisely the selected index.
If that position remains vacant, a subsequent put can
only follow its success edge. This invariant excludes
the retry path of a restoration after extraction.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

theorem Fits.vacancy {i : Nat} (h : Fits fs vs) (v : fs[i]? = some .vacant) : vs[i]? = some none := by
  have ok := h.at_ i
  have bound : i < vs.size := h.size ▸ (Array.getElem?_eq_some_iff.mp v).1
  simp only [getElem!_def,v,getElem?_pos vs i bound] at ok
  cases h' : vs[i] <;> simp only [h'] at ok
  · simp [bound,h']
  · cases ok

theorem insertion (info : block s src = some (.cells n,fs)) (k : argument s idx = some pos)
    (vacant : fs[pos.toNat]? = some .vacant) : Ensures s (.sput src idx elem) (fun out => out.ok) := by
  intro t _ _ out fit raw
  obtain ⟨⟨num,xs⟩,read,raw⟩ := Result.bind_ok raw
  have located := (fit.indexed info read).2.vacancy vacant
  obtain ⟨j,got,raw⟩ := Result.bind_ok raw
  cases fit.known got k
  simp only [located] at raw
  obtain ⟨v,_,more⟩ := Result.bind_ok raw
  cases Except.ok.inj more
  rfl

theorem extraction (info : block s src = some (.cells n,fs)) (k : argument s idx = some pos) :
    Ensures s (.stake src idx elem) (fun out => out.ok → maybeLive (cell fs pos.toNat) ∧
      Fits ((s.set! src (.group (.cells (n-1)) (fs.set! pos.toNat .vacant))).set! elem (cell fs pos.toNat)) out.slots) := by
  intro t _ _ out fit raw yes
  obtain ⟨⟨num,xs⟩,read,raw⟩ := Result.bind_ok raw
  obtain ⟨rfl,contents⟩ := fit.indexed info read
  obtain ⟨j,got,raw⟩ := Result.bind_ok raw
  cases fit.known got k
  cases eq : xs[pos.toNat]?.join <;> simp only [eq] at raw <;> cases Except.ok.inj raw
  · contradiction
  · have val := contents.cell eq
    exact ⟨val.possible,(fit.set ((contents.set .vacant _).group rfl) _).set val _⟩

def cellWrites : Reader
  | s,.stake src idx elem => do
    let ⟨(.cells n,fs),info⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    let table := Fact.group (.cells (n-1)) (fs.set! i.toNat .vacant)
    let val := cell fs i.toNat
    return possible s _ (maybeLive val) ((s.set! src table).set! elem val) (extraction info k)
  | s,.sput src idx elem => do
    let ⟨(.cells n,fs),info⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    let some ⟨.vacant,empty_⟩ := fs[i.toNat]?.attach | none
    let table := Fact.group (.cells (n+1)) (fs.set! i.toNat s[elem]!)
    return certain s _ true ((s.set! elem .vacant).set! src table) (by
      intro _ _ _ _ fit raw
      have ok := insertion info k empty_ fit raw
      exact ⟨ok,inserted info k fit raw ok⟩)
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
