-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.ByteMap

namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open MapSpec

def mapOpcodes := ["set","add","le","bytes.len","divmod",
  "call","sub","lt","eq","mul","bytes.read","bytes.write","jump","return"]

private def mapOp (ws : List String) := mapOpcodes.contains (ws.headD "")

private abbrev Block := String × List (List String)

private def valid (items : List Block) := items.all fun blk => blk.2.all mapOp

private def filled (spec : MapSpec) (loc : String) (body : Array Line) :=
  SourceRows.All (fun l => l.location = loc ∧ mapOp l.words ∧ l.issuers = (spec.row loc l.words).issuers) body

private theorem packed {blocks : List Block} (ok : valid blocks) :
    filled spec loc (spec.assemble loc blocks).1 := by
  unfold MapSpec.assemble
  refine blocks.foldlRecOn (motive := fun a : Array Line × List (String × Nat) => filled spec loc a.1)
    _ SourceRows.All.empty ?_
  rintro ⟨body,labels⟩ before ⟨label,lines⟩ mem
  have ready := List.all_eq_true.mp ok _ mem
  refine lines.foldlRecOn (motive := filled spec loc) _ before ?_
  intro _ prior words member
  exact SourceRows.All.push.mpr ⟨prior,rfl,List.all_eq_true.mp ready _ member,rfl⟩

@[simp] private theorem is_bytes : (MapCapture.bytes == MapCapture.bytes) = true := rfl

@[simp] private theorem word : (MapCapture.word == MapCapture.bytes) = false := rfl

private theorem safe (spec : MapSpec) (name origin loc private_) :
    filled spec loc (spec.elaborate name origin loc private_).body := by
  unfold MapSpec.elaborate MapSpec.procedure
  dsimp only [Id.run,pure,bind,Id.instMonad]
  simp only [if_true]
  apply packed
  cases spec.capture
  case' some c => cases c
  all_goals
    cases spec.inPlace <;> cases spec.reverseInput <;>
      cases (spec.input.bytes == spec.output.bytes) <;> simp [valid]
  all_goals repeat' first | rfl | constructor

theorem map_opcodes (spec : MapSpec) (name origin loc private_) {row : Line} (mem : row ∈ (spec.elaborate name origin loc private_).body) :
    row.words.headD "" ∈ mapOpcodes :=
  List.contains_iff_mem.mp (safe spec name origin loc private_ row mem).2.1

/-- Only mapper calls carry the declaration’s private-worker grant. -/
theorem map_grants (spec : MapSpec) (name origin loc private_) {row : Line}
    (mem : row ∈ (spec.elaborate name origin loc private_).body) :
    row.issuedIn = if row.words.head? == some "call" then spec.issuer? else none := by
  rw [Line.issuedIn,(safe spec name origin loc private_ row mem).2.2]
  unfold MapSpec.row
  split <;> cases h : spec.issuer? <;> rfl

theorem mapped (spec : MapSpec) (name origin loc private_) :
    NoFaultSite (spec.elaborate name origin loc private_) := by
  intro row mem fault
  have present := map_opcodes spec name origin loc private_ mem
  simp [fault,mapOpcodes] at present

theorem mappedSource (spec : MapSpec) (d : Proc) :
    Retains d {(spec.elaborate d.name d.origin d.location d.isPrivate) with sourceName := d.sourceName} := by
  refine ⟨⟨?_,rfl,?_⟩,?_⟩
  · unfold MapSpec.elaborate MapSpec.procedure
    simp only [Id.run,pure,bind,Id.instMonad]
    rfl
  · unfold MapSpec.elaborate MapSpec.procedure
    simp only [Id.run,pure,bind,Id.instMonad]
    rfl
  intro row mem
  exact .new (.inl (safe spec d.name d.origin d.location d.isPrivate row mem).1)
    (mapped spec d.name d.origin d.location d.isPrivate row mem)

end ViveProofs.Diagnostics.Signatures
