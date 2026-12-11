-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Loops

/-! The scalar header and local-variable index retain the current document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

def review (idx : Index) := (idx.doc,idx.error)

/-- A local-value pass can add checked uses while preserving these fields. -/
def inspection (idx : Index) := (review idx,idx.methodSites)

private def columns (idx : Index) := (inspection idx,idx.globals)

private theorem indexed (idx : Index) : columns (idx.scalarLocals fs) = columns idx := by
  unfold Index.scalarLocals; index_loops
  apply fixed columns
  intro f i
  apply fixed columns
  rintro ⟨⟨l,c⟩,o⟩ j
  simp only [Id.run]
  repeat' first | rfl | split

@[simp] theorem locals_inspection (idx : Index) : inspection (idx.scalarLocals fs) = inspection idx :=
  congrArg Prod.fst (indexed idx)

@[simp] theorem locals_review (idx : Index) : review (idx.scalarLocals fs) = review idx :=
  congrArg Prod.fst (locals_inspection idx)

@[simp] theorem locals_globals (idx : Index) : (idx.scalarLocals fs).globals = idx.globals := congrArg Prod.snd (indexed idx)

@[simp] theorem locals (idx : Index) : (idx.scalarLocals fs).doc = idx.doc :=
  congrArg Prod.fst (locals_review idx)

@[simp] theorem scalarMembers (idx : Index) : (idx.scalarMembers p).doc = idx.doc := by
  unfold Index.scalarMembers; index_loops
  rw [locals]
  apply kept
  intro f i; simp only [Id.run]; split <;> rfl

@[simp] theorem values (idx : Index) : (idx.frameValues frontend).doc = idx.doc := rfl

@[simp] theorem surfaceHeader (doc : Document) : (Vive.Editor.surfaceHeader doc graph).doc = doc := by
  unfold Vive.Editor.surfaceHeader; index_loops
  apply kept
  rintro ⟨q,m⟩ i
  simp only [Id.run]
  split <;> apply kept <;> rintro ⟨name,raw⟩ j <;> simp only [Id.run]
  all_goals repeat' first | rfl | exact noted .. | split


end State

end ViveProofs.Diagnostics.Editor
