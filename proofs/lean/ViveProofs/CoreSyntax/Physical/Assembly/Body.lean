-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Section

/-! A raw assembly body is the concatenation of complete target
    sections. Its returned alternatives retain source order. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Line)
open Vive.Core.Assembly (Variant)
open Vive.Core.Syntax.Assembly (add)
open Header (bind_iff)

inductive Body : List Line → List Variant → Prop
  | empty : Body [] []
  | next (head : Section src variant) (tail : Body rows vs) : Body (src ++ rows) (variant::vs)

theorem Body.append (a : Body rows vs) (b : Body more ws) : Body (rows ++ more) (vs ++ ws) := by
  induction a with
  | empty => exact b
  | next head _ ih => rw [List.append_assoc]; exact .next head ih

theorem Body.fold (h : Body rows vs) (prior : List Variant) : rows.foldlM add prior = .ok (vs.reverse ++ prior) := by
  induction h generalizing prior with
  | empty => rfl
  | next head _ ih =>
    rw [List.foldlM_append,head.fold]
    simpa [bind,Except.bind] using ih (_::prior)

private inductive Seen : List Line → List Variant → Prop
  | empty : Seen [] []
  | last (before : Seen pre vs) (last_ : Section src v) : Seen (pre ++ src) (v::vs)

private theorem Seen.body (seen : Seen rows vs) : Body rows vs.reverse := by
  induction seen with
  | empty => exact .empty
  | last _ last ih => simpa using ih.append (.next last .empty)

private theorem Seen.add (seen : Seen rows vs) (event : Step (line : Line).words vs out) : Seen (rows ++ [line]) out := by
  generalize eq : line.words = ws at event
  cases event with
  | target h => exact .last seen (.target eq h)
  | clobber rs =>
    cases seen with | last prev last =>
      rw [List.append_assoc]; exact .last prev (.clobber last eq rs)
  | inputs role names =>
    cases seen with | last prev last =>
      rw [List.append_assoc]; exact .last prev (.inputs last eq role names)
  | instruction =>
    cases seen with | last prev last =>
      rw [List.append_assoc]; exact .last prev (.instruction last eq)

private theorem collect (seen : Seen rows vs) (more : List Line) (read : more.foldlM add vs = .ok out) :
    Seen (rows ++ more) out := by
  induction more generalizing rows vs with
  | nil => cases read; simpa using seen
  | cons head tail ih =>
    rw [List.foldlM_cons,bind_iff] at read
    obtain ⟨_,step,done⟩ := read
    simpa using ih (seen.add (step_iff.mp step)) done

theorem body_iff (rows : List Line) : rows.foldlM add [] = .ok vs ↔ Body rows vs.reverse := by
  constructor
  · intro read; exact (collect .empty rows read).body
  · intro h; simpa using h.fold []

theorem Body.groups (body : Body src variants) : ∃ groups, groups.flatten = src ∧ Types.Each Section groups variants := by
  induction body with
  | empty => exact ⟨[],rfl,.nil⟩
  | next head _ ih =>
    obtain ⟨_,rfl,tail⟩ := ih
    exact ⟨_,rfl,.cons head tail⟩

theorem Body.instructions (body : Body src variants) :
    variants.flatMap (·.instructions.toList) = src.flatMap lines := by
  induction body with
  | empty => rfl
  | next head _ ih => simp [head.instructions,ih]

theorem Body.target_count (body : Body src variants) : (src.filterMap start?).length = variants.length := by
  induction body with
  | empty => rfl
  | next head _ ih =>
    obtain ⟨_,_,_,_,rfl,tag,_,_,empty⟩ := head.first
    simp [start?,tag,empty,ih]

end ViveProofs.CoreSyntax.Physical.Assembly
