-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Preservation
import Vive.Core.Reference.Typing.Readiness.Bytes
import Vive.Core.Reference.Typing.Readiness.Boundary
import Vive.Core.Reference.Typing.Readiness.Storage

/-! The operand judgments imply that each actual read in the value
    machine has its expected representation. Structural keys require
    lowering, and scheduler operations have their own interpreter. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition

variable {resources : Resources}

def direct : Op → Bool
  | .call .. | .bank .. | .protocol .. | .choice | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs ..
  | .openScalar .. => false
  | _ => true

private theorem variant_input (kind : Variant rs ty tags borrowed) : accepts rs ty (.variant borrowed) := by
  cases borrowed
  · change layout rs ty = .choice tags at kind
    simp only [accepts, kind]
    rfl
  · obtain ⟨t, rfl, eq⟩ := kind
    change StorageRead.accepts true (layout rs t) (.variant true)
    rw [eq]
    rfl

/-- Only host primitives and variant selection depend on global record layouts. -/
theorem ready (forms : (op matches .host .. | .caseOf ..) → RecordForms g.records) (sig : Signature g)
    (types : HasOperands g op) (reads : Reads g f op) (plain : direct op) (text_ : readsText op = false) :
    Ready g.records (row g f) op := by
  cases op <;> try contradiction
  case' fillRange _ first _ _ => cases first
  case scalar => exact scalar_inputs types reads
  case destination => exact destination_inputs types reads
  case host => exact host_inputs (forms rfl) types reads text_
  case object => exact .inr (.inl (object_inputs types reads))
  case lend => exact .inr (.inl (lend_inputs types reads))
  case restore => exact .inr (.inl (loan_inputs types reads))
  case equalViews => exact .inr (.inl (equal_views types reads))
  case openWindow => exact .inr (.inl (series_inputs types reads))
  all_goals
    have refs := sources reads
    have args := wordArgs types reads rfl
    have shape := types.1
    operand_facts at refs args
    dsimp only [Typing.Shape] at shape
    dsimp only [Ready, WordOperands, WordInputs, ByteOperands, ProductOperands, DenseOperands, SparseOperands, SequenceOperands]
    simp only [or_false, false_or, or_true, true_or]
  case pack | inject => intro i mem; rw [refs i mem]; rfl
  case unpack => rw [refs, product_layout shape.2]; rfl
  case caseOf _ _ _ borrowed =>
    obtain ⟨_, _, kind, _⟩ := payload_layout (forms rfl) shape.2
    apply storage_input _ (variant_input kind)
    cases borrowed <;> simpa using refs
  case borrow d i path =>
    obtain ⟨_, hit, _⟩ := Option.map_eq_some.mp shape
    have field : (row g f)[i]! = .data (layout g.records (g.ty i)) := by
      cases indirect : path.indirect <;> simpa [indirect] using refs
    rw [field, project_layout hit]
    rfl
  case load => exact ⟨storage_input refs (words_input shape.2), args⟩
  case openSpan => exact ⟨storage_input refs (words_input shape.2.2), args.2, args.1⟩
  case byteStore => rw [refs, mutable_byte_layout shape]; exact ⟨data_fits,args.2,args.1⟩
  case byteLoad => rw [refs, octet_layout shape.2]; exact ⟨data_fits, args⟩
  case borrowCell => exact ⟨storage_input refs (cell_input sig types), args⟩
  case cellStorage dst src narrow =>
    obtain ⟨_,_,source,_⟩ := shape
    apply storage_input refs
    rw [source]
    cases narrow <;> rfl
  case openSlice => exact ⟨storage_input refs (window_input sig types), args.2, args.1⟩
  case len => exact storage_input refs (length_input sig types)
  case capacity => exact storage_input refs (buffer_input shape.2)
  case slen | scap => exact storage_input refs (indexed_input shape.2)
  case shas => exact ⟨storage_input refs (indexed_input shape), args⟩
  case smask => exact ⟨storage_input refs (indexed_input shape.2), args⟩
  case sfind => exact ⟨storage_input refs (indexed_input shape.2), args.2, args.1⟩
  case fillRange.none | fillRange.some =>
    simp [StorageOperand,refs,shape,StorageRead.accepts,Fact.kind,layout,args,Fact.present] <;> exact True.intro
  case copyFromSlice | appendSlice =>
    obtain ⟨buf, src⟩ := shape
    split at buf <;> try contradiction
    rename_i t eq
    rw [eq] at src
    change some (Ty.slice t) = _ at src
    have slice_ := (Option.some.inj src).symm
    simp [StorageOperand, refs, eq, slice_, StorageRead.accepts, Fact.kind, layout, args]
  case compactClose =>
    obtain ⟨buf, src⟩ := shape
    split at buf <;> try contradiction
    rename_i t eq
    rw [eq] at src
    change some (Ty.compact t) = _ at src
    have cur := (Option.some.inj src).symm
    simp [StorageOperand, refs, cur, StorageRead.accepts, Fact.kind, layout]
  case smove =>
    obtain ⟨buf, same⟩ := shape
    split at buf <;> try contradiction
    rename_i t eq
    simp [StorageOperand, refs, ← same, eq, StorageRead.accepts, Fact.kind, layout, args]
  case exchange | compactOpen | compactLast | exchangeField =>
    first | have kind := shape.2.1 | have kind := shape.1
    split at kind <;> try contradiction
    all_goals
      rename_i eq
      simp [StorageOperand, refs, eq, StorageRead.accepts, Fact.cursor?, Fact.kind, Fact.present, layout, args]
  case reserve | shrinkTo | swap | copyWithin | extendWithin | reverseRange | releaseEmpty | smoveWithin | srotate =>
    split at shape <;> try contradiction
    all_goals
      rename_i eq
      simp [StorageOperand, refs, eq, StorageRead.accepts, Fact.kind, layout, args]
  case boolEq | lookup => simp [WordOperand, refs, shape, layout, data_fits]
  all_goals first
    | exact args
    | simp [args, refs, shape, Fact.present, Fact.kind, layout, StorageOperand, StorageRead.accepts, data_fits]


/-- A direct primitive produces an effect, whose flag selects success
    or refusal. Text equality also requires both regions to be addressable. -/
theorem Realizes.runs (forms : RecordForms g.records) (sig : Signature g) (before : Realizes g f s)
    (types : HasOperands g op) (reads : Reads g f op) (plain : direct op) (text_ : TextRegions s mem op) :
    ∃ out, runOp policy s mem op = .ok out := by
  cases text : readsText op
  · exact (before.forget.facts (args := #[])).runs (ready (fun _ => forms) sig types reads plain text)
  · cases op <;> try contradiction
    case host request =>
      cases request <;> try contradiction
      exact before.textEq types reads text_

end Vive.Core.Reference.Typed
