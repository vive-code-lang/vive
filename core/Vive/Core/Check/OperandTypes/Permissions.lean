-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Immediate
import Vive.Core.Check.OperandTypes.Buffers
import Vive.Core.Check.Resolve.Opcode
import Vive.Core.Check.Nominals
import Vive.Core.Check.OperandTypes.Floating

/-! Operand resolution supplies the structural duties for copies,
    comparisons, hashes and bulk buffer writes. -/
namespace Vive.Core.Check.OperandScope
open Result

local macro "sources" : tactic => `(tactic| (
  readSteps
  all_goals repeat' first | exact True.intro | split
))

private theorem integer_ : Ensures (Immediate g) (typedInteger d fn dst inputs) := by
  unfold typedInteger resolveInteger
  sources

private theorem lane_ : Ensures (Immediate g) (resolveLane d dst op inputs) := by
  unfold resolveLane
  sources

private theorem scalar_ (m : Matched d g) : Ensures (Immediate g) (resolveScalar d name dst inputs) := by
  scalarCases (apply through m.floating; rintro ⟨i,p⟩ ⟨_,ty⟩)
  all_goals sources
  change Requirements.Valid g.records .copy (g.ty i)
  rw [ty]
  rfl

private theorem typedFloat_ (m : Matched d g) : Ensures (Immediate g) (typedFloating d name dst inputs) := by
  have concrete := scalar_ (name:=name) (dst:=dst) (inputs:=inputs) m
  unfold Ensures at concrete ⊢
  intro op ok
  rcases typedFloating_cases ok with closed | ⟨_,_,_,_,_,_,rfl⟩
  · exact concrete _ closed
  · exact True.intro

private theorem sparse_ : Ensures (Immediate g) (resolveSparseOp rs d words) := by
  opcodeCases resolveSparseOp
  case fallback => exact ensures_throw _
  all_goals sources

private theorem transfer_use (source : Requirements.Valid rs k t) (lookup : SameLookup rs ts) (direct : k ≠ .object) :
    Requirements.Valid ts k t := by
  apply source.extend direct
  intro u fields found
  have same (n : String) : rs.find? (·.name == n) = ts.find? (·.name == n) := by
    simpa only [findDecl?_eq] using congrFun lookup n
  cases u
  case named n args =>
    change (findDecl? rs Record.name n >>= _) = _ at found
    change (findDecl? ts Record.name n >>= _) = _
    cases k <;> simp only [ThreadAccess.step,ThreadAccess.stepWith,findDecl?_eq,same] at found ⊢ <;> exact found
  all_goals exact found

private theorem allowed (lookup : SameLookup rs ts) (k : Typing.Duty) (kind : k ≠ .object) :
    Ensures (fun _ => Requirements.Valid ts k t) (k.property.check rs t) := by
  unfold Requirements.Property.check
  split
  · apply (ensures_pure _).mpr
    exact transfer_use (by assumption) lookup kind
  exact ensures_throw _

private theorem tested (lookup : SameLookup rs ts) (k : Typing.Duty) (kind : k ≠ .object) {props : List Requirements.Property}
    (check_ : props.forM (fun prop => prop.check rs t) = .ok ()) (mem : k.property ∈ props) : Requirements.Valid ts k t := by
  have got := forM_ok check_ mem
  have copy := allowed (t:=t) lookup k kind
  unfold Ensures at copy
  exact copy _ got

private theorem buffer_ : Ensures (fun op => Requirements.bulkUses op = none → Immediate g op) (resolveBufferOp d words) := by
  opcodeCases resolveBufferOp
  case fallback => exact ensures_throw _
  all_goals
    readSteps
    all_goals intro no; first | exact True.intro | contradiction

private theorem storage_ (m : Matched d g) (lookup : SameLookup rs g.records) : Ensures (Immediate g) (resolveStorageOp rs d words) := by
  unfold resolveStorageOp
  split
  · simpa using sparse_
  apply through (buffer_ (g:=g))
  intro op plain
  split
  · rename_i dst props yes
    apply through m.bufferElem
    intro t ty
    apply ensures_bind.mpr
    rintro ⟨⟩ pass
    apply (ensures_pure _).mpr
    exact bulk yes ty (tested lookup .copy (by decide) pass) (tested lookup .forget (by decide) pass)
  apply (ensures_pure _).mpr
  apply plain
  rename_i missing
  cases hit : Requirements.bulkUses op
  · rfl
  rename_i pair_
  exact (missing pair_.1 pair_.2 hit).elim

private theorem word_ : Ensures (Immediate g) (resolveWordOp d words) := by
  opcodeCases resolveWordOp
  all_goals repeat' first | exact ensures_throw _ | split
  all_goals sources

-- Match each duty to its property before expanding the structural check.
attribute [local irreducible] Requirements.Property.check

private theorem keys (m : Matched d g) (lookup : SameLookup p.records g.records) : Ensures (Immediate g) (resolveKeyOp p d words) := by
  opcodeCases resolveKeyOp
  case fallback => exact ensures_throw _
  all_goals
    readSteps
      (Requirements.Property.check => first
        | (apply through (allowed lookup .key (by decide)); intro _ _)
        | (apply through (allowed lookup .order (by decide)); intro _ _))
      (Check.refElem => apply through m.refElem; intro _ _)
    all_goals repeat' readStep
    all_goals first | exact True.intro | (dsimp only [Immediate]; simp_all [m.ty,Ty.referent,Requirements.Valid,Typing.Duty.property])

private theorem storage_measure (kind : StorageMeasure) : Immediate g (kind.op d s) := by
  cases kind <;> exact True.intro

private theorem normal_ (m : Matched d g) (lookup : SameLookup p.records g.records) :
    Ensures (Immediate g) (resolveOrdinaryOp p d words) := by
  sectionCases resolveOrdinaryOp using
    simp only [malformedInstruction,ensures_throw,keys m lookup,word_,storage_ m lookup]
  case pack | unpack => unfold resolveProduct; sources
  case inject | «case» => unfold resolveVariant; sources
  case view_open | view_int_bytes => unfold openView; sources
  case bytes_equal | slice_equal | slice_eq_words =>
    readSteps (OperandScope.typed => apply through m.checkedTyped; rintro _ ⟨_,_⟩)
    all_goals try simp only [m.ty] at *
    all_goals dsimp only [Immediate]
    all_goals simp_all [show (Ty.slice .word).isIntegerSlice = true from rfl]
  case dup | borrow_place | read_place | ref_u8 | ref_word | array_fill =>
    readSteps
      (OperandScope.typed => apply through m.checkedTyped; rintro _ ⟨_,_⟩)
      (Requirements.Property.check => apply through (allowed lookup .copy (by decide)); intro _ _)
    all_goals repeat' readStep (OperandScope.typed => apply through m.checkedTyped; rintro _ ⟨_,_⟩)
    all_goals try simp only [m.ty] at *
    all_goals first
      | exact True.intro
      | exact storage_measure _
      | (apply immediate_place; first | assumption | (simp_all <;> rfl))
      | (dsimp only [Immediate]; simp_all [Requirements.Valid,Typing.Duty.property])
  all_goals sources

theorem Matched.immediate (m : Matched d g) (lookup : SameLookup p.records g.records) :
    Ensures (Immediate g) (resolveOp p d words) := by
  unfold resolveOp
  repeat' first
    | simp only [pure_bind,bind_pure,integer_,lane_,scalar_ m,typedFloat_ m,normal_ m lookup]
    | split
    | exact ensures_throw _
  all_goals sources

end Vive.Core.Check.OperandScope
