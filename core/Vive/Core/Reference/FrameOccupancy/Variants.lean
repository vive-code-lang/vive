-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Values
import Vive.Core.Reference.FrameOccupancy.Dense
import Vive.Core.Reference.FrameOccupancy.Moving

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

private def borrowValues (s : Slots) (ids : List Nat) (vs : List Value) :=
  (ids.zip vs).foldl (fun slots (i,v) => slots.set! i (some (.reference v))) s

private theorem borrowed (seen : Matches rs args a s) (held : Fact.Holds rs args (some parent) src)
    (paths : ∀ x ∈ vs, Projection parent (.reference x))
    (product : Shaped rs (.product ts) (.record vs)) (ids : List Nat) :
    Matches rs args (borrowFields src a ids ts) (borrowValues s ids vs) := by
  induction ids generalizing a s ts vs with
  | nil => exact seen
  | cons i rest ih =>
    cases product with
    | product width each =>
      cases vs <;> cases ts <;> simp only [List.length_nil,List.length_cons,Nat.succ.injEq] at width
      · exact seen
      · contradiction
      · contradiction
      · rename_i x xs t ty
        have child := Fact.project held (paths x (.head _)) (.reference (each t x (.head _)))
        exact ih (seen.put i child) (fun y hit => paths y (.tail _ hit))
          (.product width (fun t v hit => each t v (.tail _ hit)))

private theorem nonowning (a : Asset) (ids : List Nat) (vs : List Value) (s : Slots)
    (distinct : ids.Nodup) (ready : ∀ i ∈ ids, a.slot s[i]! = 0) :
    a.frame (borrowValues s ids vs) = a.frame s := by
  induction ids generalizing vs s with
  | nil => rfl
  | cons i ids ih =>
    cases vs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨apart,rest⟩ := List.nodup_cons.mp distinct
      change a.frame (borrowValues (s.set! i (some (.reference x))) ids xs) = _
      rw [ih _ _ rest]
      · exact a.replace (by simp [ready i (.head _)])
      intro j hj
      rw [Slots.set_other (show i ≠ j from fun eq => apart (eq.symm ▸ hj))]
      exact ready j (.tail _ hj)

@[simp] theorem borrowedPayload?_eq (rs : List Record) (ty : Ty) (tag : Nat) :
    borrowedPayload? rs ty tag = match layout rs ty with
      | .choice tags => tags[tag]?
      | _ => none := by
  cases ty <;> try rfl
  case integer d => by_cases h : d.storage = .octet <;> simp [layout,Layout.integer,h,borrowedPayload?]
  case host k => cases k <;> rfl
  case named name args =>
    simp only [layout,borrowedPayload?]
    cases rs.find? (·.name == name) with
    | none => rfl
    | some r =>
      by_cases host : r.isHostOwned
      · simp [host]
      by_cases empty : r.cases = []
      · simp [host,empty]
      simp [host,empty,Record.payloadTypes_at]

theorem variants_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : variants rs a op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  case caseOf src tag ids shared =>
    cases shared <;> try contradiction
    simp only [variants,borrowedPayload?_eq] at check
    split at check <;> try contradiction
    rename_i ty kind
    split at check <;> try contradiction
    rename_i tags layout
    cases tagAt : tags[tag]? <;> simp only [tagAt,bind,Option.bind] at check
    · contradiction
    split at check <;> cases check
    rename_i valid
    obtain ⟨_,read,done⟩ := Result.bind_ok raw
    obtain ⟨_,held,rest⟩ := Result.bind_ok read
    cases seen.value (.inr kind) held with
    | reference target =>
      rw [layout] at target
      cases target with
      | choice alt body =>
        cases rest
        dsimp only at done
        split at done <;> cases done
        · exact .no seen
        rename_i same
        have eq : _ = tag := beq_iff_eq.mp (by simpa using same)
        rw [eq,tagAt] at alt
        cases alt
        have reached := source_slot held ▸ seen.slot src
        refine ⟨borrowed seen reached ?_ body ids,fun _ => preserved fun key =>
          nonowning key ids _ s valid.2.1 (fun i hit => omitted key (seen.slot i) (List.all_eq_true.mp valid.2.2 i hit))⟩
        intro x hx
        obtain ⟨j,atJ⟩ := List.getElem?_of_mem hx
        exact .cell (index := j+1) atJ

end Vive.Core.Reference.FrameOccupancy.Composition
