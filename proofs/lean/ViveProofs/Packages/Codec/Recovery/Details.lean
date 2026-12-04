-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Reader

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Body InputKey)
open scoped Vive.Compiler.Package.WordCodec

def details (d : Proc) (priv fault : Bool) : Details :=
  ⟨d.location,d.sourceSlots,priv,fault,d.tabulate.map (·.location),
    (d.args ++ d.locals).map (·.location),d.body.map (·.location)⟩

def Details.encode (d : Details) := Json.arr #[toJson d.location,toJson d.sourceSlots,toJson d.hidden,
  toJson d.fault,toJson d.table,toJson d.slots,toJson d.sites]

theorem Details.read (d : Details) : Details.decode d.encode = .ok d := by
  change (do
    let loc ← fromJson? (toJson d.location)
    let src ← fromJson? (toJson d.sourceSlots)
    let hidden ← fromJson? (toJson d.hidden)
    let fault ← fromJson? (toJson d.fault)
    let table ← fromJson? (toJson d.table)
    let slots ← fromJson? (toJson d.slots)
    let sites ← fromJson? (toJson d.sites)
    return Details.mk loc src hidden fault table slots sites) = .ok d
  simp only [Roundtrip.restored,bind,Except.bind,pure,Except.pure]

def attributes (b : Body) := details b.decl b.decl.isPrivate b.excludesExplicitFault

theorem fields {b : Body} (valid : b.details? = some data) : Details.decode data = .ok (attributes b) := by
  have same : data = (attributes b).encode := by
    unfold Body.details? at valid
    rcases b with ⟨d,_,_,_,_,_⟩
    simp only at valid
    cases yes : d.locals.any (·.byteLiteral.isSome) <;> rw [yes] at valid
    · exact (Option.some.inj valid).symm
    · contradiction
  rw [same,Details.read]

private theorem actual (xs : List Slot) (more : List (Option String)) :
    slots (xs.map fun s => {s with location := none}) (xs.map (·.location) ++ more) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private theorem given (xs : List Slot) :
    slots (xs.map fun s => {s with location := none}) (xs.map (·.location)) = xs := by
  simpa using actual xs []

private theorem lines (xs : Array Line) :
    sites ((xs.map fun l => {l with location := ""}).map text) (xs.map (·.location)) = xs.map text := by
  have rows (ys : List Line) :
      (((ys.map fun l => {l with location := ""}).map text).zipWith
        (fun (l : Line) site => {l with location := site}) (ys.map (·.location))) = ys.map text := by
    induction ys with
    | nil => rfl
    | cons y ys ih => exact congrArg (text y :: ·) ih
  simp only [sites,Array.toList_map,rows]
  exact Array.toList_inj.mp (by simp)

private theorem restoreTable (t : Option TableSpec) :
    ((t.map fun t => {t with location := ""}).map fun s => {s with location := (t.map (·.location)).getD ""}) = t := by
  cases t <;> rfl

/-- Reattach the locations removed by the persistent key. The
    selector receives the exact projected declaration in source order. -/
theorem restore_decl (d : Proc) (visibility fault : Bool) :
    restoreLocations (procedure (InputKey.withoutLocations d)) (details d visibility fault) = procedure d := by
  simp only [restoreLocations,procedure,InputKey.withoutLocations,details,List.map_append,List.length_map,
    actual,lines,restoreTable]
  simp [given]

end ViveProofs.Packages.Codec.Recovery
