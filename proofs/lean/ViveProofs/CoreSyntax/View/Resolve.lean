-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Words
import ViveProofs.CoreSyntax.View.Bank
import ViveProofs.Text.Prefix

/-! The main Core operation decoder dispatches the five bank
    instructions to the same reader used by the System frontend. -/
namespace ViveProofs.CoreSyntax
open Vive.Core
open Vive.Frontend (bankOperation)

def bankNames := ["save","restore","copy","views","cleanup"]

private theorem no_dot (h : name ∈ bankNames) : '.' ∉ name.toList := by
  simp only [bankNames,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem no_int (h : name ∈ bankNames) : IntFn.parse? name = none := by
  simp only [bankNames,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem no_lane {name : String} (h : '.' ∉ name.toList) : IR.LaneOp.parse? name = none := by
  cases parsed : IR.LaneOp.parse? name with
  | none => rfl
  | some op =>
    rw [(IR.LaneOp.parse?_iff ..).mp parsed] at h
    change '.' ∉ "lane.".toList ++ op.name.toList at h
    exact (h (List.mem_append.mpr (.inl (by decide)))).elim

private theorem no_float {name : String} (h : '.' ∉ name.toList) : name.startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,src⟩ := (Text.startsWith_iff ..).mp hit
  rw [src] at h
  exact h (List.mem_append.mpr (.inl (by decide)))

theorem bank_reader (h : name ∈ bankNames) :
    Check.resolveOp p s (name :: args) =
      (do return .bank (← bankOperation (s.decl.slots.map (·.name)) (name :: args))) := by
  have plain := no_dot h
  have dot := (Text.contains_false ..).mpr plain
  have bank : ["save","restore","copy","views","cleanup"].contains name := List.contains_iff_mem.mpr h
  cases args <;>
    simp only [Check.resolveOp,no_int h,no_lane plain,no_float plain,pure_bind,bind_pure,
      dot,bank,List.headD_cons,Bool.false_and,Bool.false_eq_true,if_false,if_true]

theorem resolve_bank_iff (h : name ∈ bankNames) : Check.resolveOp p s (name :: args) = .ok op ↔
    ∃ bank, BankForm (s.decl.slots.map (·.name)) (name :: args) bank ∧ op = .bank bank := by
  rw [bank_reader h,Header.bind_iff]
  simp only [bankOperation_iff,pure,Except.pure,Except.ok.injEq]
  simp [eq_comm]

theorem resolve_views_iff : Check.resolveOp p s ("views" :: name :: args) = .ok op ↔
    ∃ slot tree, Index (s.decl.slots.map (·.name)) name slot ∧ View.Form args tree ∧ op = .bank (.views slot tree) := by
  rw [resolve_bank_iff (by decide)]
  constructor
  · rintro ⟨_,bank,rfl⟩
    generalize src : "views" :: name :: args = words at bank
    cases bank <;> simp at src
    case views dst syntax_ =>
      obtain ⟨rfl,rfl⟩ := src
      exact ⟨_,_,dst,syntax_,rfl⟩
  · rintro ⟨_,_,dst,syntax_,rfl⟩
    exact ⟨_,.views dst syntax_,rfl⟩

/-- A complete physical views instruction, with its operands separated
    from a continuation and no materialized literal table. -/
theorem view_instruction_iff (cut : Cut Decode.operand line.words ("views" :: owner :: args) edge.words)
    (source : line.literalTable = none) :
    Check.resolveLine p s labels size pc line none = .ok ins ↔
      ∃ slot tree, Index (s.decl.slots.map (·.name)) owner slot ∧ View.Form args tree ∧
        Decode.Connected labels size pc (.bank (.views slot tree)) edge ins := by
  have plain : ¬Decode.Direct line.words := by
    have head : line.words.head? = some "views" := by rw [cut.source]; rfl
    rintro ⟨_,h⟩
    generalize line.words = raw at head h
    cases h <;> simp at head
  rw [Decode.operand_iff plain cut]
  have off : Vive.Source.LayoutQuery.fromOp? (("views" :: owner :: args).headD "") = none := rfl
  simp only [source,Decode.Primitive,Decode.unmeasured off,resolve_views_iff]
  constructor
  · rintro ⟨_,⟨_,_,index,h,rfl⟩,edge_⟩
    exact ⟨_,_,index,h,edge_⟩
  · rintro ⟨_,_,index,h,edge_⟩
    exact ⟨_,⟨_,_,index,h,rfl⟩,edge_⟩

end ViveProofs.CoreSyntax
