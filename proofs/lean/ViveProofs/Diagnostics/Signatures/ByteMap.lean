-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.ByteMap

namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open MapSpec

def mapOpcodes := ["set","bytes.load","shl","xor","add","le","shr","and","bytes.store","bytes.len","divmod",
  "call","sub","lt","eq","mul","bytes.read","bytes.write","jump","return"]

private def mapOp (ws : List String) := mapOpcodes.contains (ws.headD "")

private theorem load (a : ByteLayout) (v : String) : (loadElement a v).all mapOp := by
  cases a <;> rfl

private theorem store (a : ByteLayout) (v : String) : (storeElement a v).all mapOp := by
  cases a <;> rfl

private abbrev Block := String × List (List String)

private abbrev Acc := MProd (Array Line) (List (String × Nat))

private def valid (items : List Block) := items.all fun blk => blk.2.all mapOp

private def filled (spec : MapSpec) (loc : String) (body : Array Line) :=
  SourceRows.All (fun l => l.location = loc ∧ mapOp l.words ∧ l.issuers = (spec.row loc l.words).issuers) body

private theorem walk {xs : List α} {step : α → β → Id (ForInStep β)} (P : β → Prop) (start : P init)
    (each : ∀ x ∈ xs, ∀ v, P v → ControlFlow.Yields P (step x v).run) : P (forIn xs init step).run := by
  induction xs generalizing init with
  | nil => exact start
  | cons x xs ih =>
    have next := each x (by simp) init start
    rw [List.forIn_cons]
    cases h : step x init <;> rw [h] at next
    · contradiction
    · exact ih next (fun a m => each a (List.mem_cons_of_mem _ m))

private theorem write (spec : MapSpec) (loc : String) (rows : List (List String)) (safe : rows.all mapOp)
    (before : filled spec loc start) :
    filled spec loc (forIn (m := Id) rows start fun ws body => pure (.yield (body.push (spec.row loc ws)))).run := by
  refine walk (filled spec loc) before ?_
  intro x mem body prior
  have row := List.all_eq_true.mp safe x mem
  exact SourceRows.All.push.mpr ⟨prior,rfl,row,rfl⟩

private theorem packed {step : Block → Acc → Id (ForInStep Acc)} {items : List Block}
    (step_ : ∀ label lines a, lines.all mapOp → filled spec loc a.1 →
      ControlFlow.Yields (fun v : Acc => filled spec loc v.1) (step (label,lines) a).run)
    (safe : valid items) : filled spec loc (forIn items ⟨#[],[]⟩ step).run.1 := by
  exact walk (fun v : Acc => filled spec loc v.1) SourceRows.All.empty (by
    rintro ⟨label,lines⟩ mem a
    exact step_ label lines a (List.all_eq_true.mp safe _ mem))

@[simp] private theorem is_bytes : (MapCapture.bytes == MapCapture.bytes) = true := rfl

@[simp] private theorem word : (MapCapture.word == MapCapture.bytes) = false := rfl

private theorem safe (spec : MapSpec) (name origin loc private_) :
    filled spec loc (spec.elaborate name origin loc private_).body := by
  unfold MapSpec.elaborate MapSpec.procedure
  dsimp only [Id.run,pure,bind,Id.instMonad]
  simp only [if_true]
  refine packed ?_ ?_
  · rintro label lines ⟨body,labels⟩ ready before
    dsimp only [Id.run]
    by_cases present : !label.isEmpty <;> simp only [present,↓reduceIte] <;> exact write spec loc lines ready before
  · cases spec.capture
    case' some c => cases c
    all_goals
      cases spec.inPlace <;> cases spec.reverseInput <;> simp [valid,load,store]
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
