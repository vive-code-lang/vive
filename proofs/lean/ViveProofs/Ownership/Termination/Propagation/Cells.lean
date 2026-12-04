-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Storage

/-!
# Sparse slot occupancy through insertion and lookup

An inserted cell stores the known structure of its payload.
At a proved vacancy, both a presence test and a borrow can
only take the refusal edge. When a borrow succeeds the
referenced payload preserves its own field facts.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def maybeLive : Fact → Bool | .vacant => false | _ => true

theorem Holds.possible (ok : Holds f (some v)) : maybeLive f := by cases ok <;> rfl

def cell (fs : Store) (i : Nat) := fs[i]?.getD .vacant

theorem Fits.cell (h : Fits fs vs) (hit : vs[i]?.join = some v) : Holds (Propagation.cell fs i) (some v) := by
  have got : vs[i]? = some (some v) := by cases h : vs[i]? <;> simp_all
  have size' : i < fs.size := h.size.symm ▸ (Array.getElem?_eq_some_iff.mp got).1
  simpa [Propagation.cell,getElem!_def,got,size'] using h.at_ i

def possible (s : Store) (op : Op) (can : Bool) (t : Store)
    (valid : Ensures s op (fun out => out.ok → can ∧ Fits t out.slots)) : Primitive s op :=
  if ok : can then success s op t (fun fit r h => (valid fit r h).2)
  else certain s op false s (by
    intro _ _ _ out fit r
    have no : out.ok = false := Bool.eq_false_iff.mpr (fun h => ok (valid fit r h).1)
    exact ⟨no,(runOp_refused r no).symm ▸ fit⟩)

theorem inserted (info : block s src = some (.cells n,fs)) (k : argument s idx = some pos) :
    Ensures s (.sput src idx elem) (fun out => out.ok →
      Fits ((s.set! elem .vacant).set! src (.group (.cells (n+1)) (fs.set! pos.toNat s[elem]!))) out.slots) := by
  intro t _ _ out fit raw yes
  obtain ⟨⟨num,xs⟩,read,raw⟩ := Result.bind_ok raw
  obtain ⟨rfl,contents⟩ := fit.indexed info read
  obtain ⟨j,got,raw⟩ := Result.bind_ok raw
  cases fit.known got k
  dsimp only at raw
  split at raw
  · obtain ⟨v,live,more⟩ := Result.bind_ok raw
    cases Except.ok.inj more
    exact (fit.set .vacant _).set ((contents.set (fit.read live) _).group rfl) _
  · cases Except.ok.inj raw; contradiction

private theorem indicated (info : block s src = some (.cells n,fs)) (k : argument s idx = some pos) :
    Ensures s (.shas src idx) (fun out => out.ok → maybeLive (cell fs pos.toNat) ∧ Fits s out.slots) := by
  intro t _ _ out fit raw yes
  obtain ⟨⟨num,xs⟩,read,raw⟩ := Result.bind_ok raw
  obtain ⟨_,contents⟩ := fit.indexed info read
  obtain ⟨j,got,raw⟩ := Result.bind_ok raw
  cases fit.known got k
  cases Except.ok.inj raw
  obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨(contents.cell hit).possible,fit⟩

private theorem underlying {v : Value} (sh : members (unwrap v) = some (.cells n,vs)) :
    v = .indexed n vs ∨ v = .reference (.indexed n vs) := by
  cases v <;> simp_all [members,unwrap]
  rename_i a
  cases a <;> simp_all [members]

private theorem exposed (info : block s src = some (.cells n,fs)) (k : argument s idx = some pos) :
    Ensures s (.borrowCell dst src idx) (fun out => out.ok →
      maybeLive (cell fs pos.toNat) ∧ Fits (s.set! dst (reference (cell fs pos.toNat))) out.slots) := by
  intro t _ _ out fit raw yes
  obtain ⟨j,got,raw⟩ := Result.bind_ok raw
  cases fit.known got k
  obtain ⟨v,seen,raw⟩ := Result.bind_ok raw
  obtain ⟨vs,shape,h⟩ := fit.describe seen info
  rcases underlying shape with rfl | rfl
  all_goals
    dsimp only [bind,Except.bind,pure,Except.pure] at raw
    cases eq : vs[pos.toNat]?.join <;> simp only [eq] at raw <;> cases Except.ok.inj raw <;> try contradiction
    have one := h.cell eq
    exact ⟨one.possible,fit.set one.reference _⟩

def sparse : Reader
  | s,.shas src idx => do
    let ⟨(.cells _,fs),d⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    return possible s _ (maybeLive (cell fs i.toNat)) s (indicated d k)
  | s,.borrowCell dst src idx => do
    let ⟨(.cells _,fs),d⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    let f := cell fs i.toNat
    return possible s _ (maybeLive f) (s.set! dst (reference f)) (exposed d k)
  | s,.sput src idx elem => do
    let ⟨(.cells n,fs),d⟩ ← (block s src).attach | none
    let ⟨i,k⟩ ← (argument s idx).attach
    let table := Fact.group (.cells (n+1)) (fs.set! i.toNat s[elem]!)
    return success s _ ((s.set! elem .vacant).set! src table) (inserted d k)
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
