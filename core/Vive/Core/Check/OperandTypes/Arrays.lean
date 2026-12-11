-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.OperandTypes.Objects
import Vive.Core.Check.Resolve.Arrays
import Vive.Core.Result.Lists
import Vive.Core.Typing.Traversal

/-! Array, slice and object-view operands use the same record
    lookup as the final typing environment. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem widthOfArray {g : Typing.Env} (dest : g.ty i = .word) (arr : (g.ty j).referent = .array n t) : Typing.Shape g (.len i j) := by
  refine ⟨dest,?_⟩
  cases eq : g.ty j <;> rw [eq] at arr <;> try contradiction
  all_goals cases arr <;> rfl

private theorem Matched.prefixCell (m : Matched d g) :
    Ensures (fun (i,n,t) => i < g.slots.size ∧ g.ty i = .arrayPrefix n t) (Check.prefixCell d name) := by
  unfold Check.prefixCell
  apply through m.checkedIndex
  rintro i ⟨hi,_⟩
  simp only [m.ty]
  split <;> first | exact ensures_throw _ | exact (ensures_pure _).mpr ⟨hi,by assumption⟩

private theorem Matched.table (m : Matched d g) {names : List String} {rows : List Nat}
    (out : Typed g dst (.slice .bytes)) (anchor : Typed g home .word)
    (read : names.mapM (d.typed · .bytes) = .ok rows) : Typing.HasOperands g (.host (.table dst home rows)) := by
  have items : ∀ i ∈ rows, Typed g i .bytes := by
    intro i hit
    obtain ⟨_,_,cell⟩ := mapM_produced read hit
    exact m.typed cell
  refine ⟨⟨out.2,anchor.2,fun i h => (items i h).2⟩,?_⟩
  simp [Typing.Traversal.table,List.forall_mem_append,out.1,anchor.1]
  rintro role i (⟨hit,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩)
  · exact (items i hit).1
  · exact anchor.1
  · exact out.1

private theorem opensSlice (src : (g.ty j).sliceElement? = some elem) (dst : g.ty i = .slice elem) :
    Typing.Shape g (.openSlice i j a b) := by
  dsimp only [Typing.Shape]
  rw [dst]
  unfold Ty.sliceElement? at src
  split at src <;> cases src <;> simp_all <;> exact ⟨rfl,rfl⟩

private theorem opens (lookup : SameLookup rs g.records) (dst : g.ty i = t)
    (target : t.isWindow) (window : (g.ty j).isWindow)
    (permit : ¬(t.isExclusiveView && !(g.ty j).isExclusiveView))
    (build : ObjectShape.opening rs (g.ty j) t = .ok opening) :
    Typing.Shape g (.object (.view i j a b opening)) := by
  dsimp only [Typing.Shape,Typing.Object]
  rw [dst]
  refine ⟨target,window,?_,?_⟩
  · intro exclusive
    simpa [exclusive] using permit
  have same : ObjectShape.opening rs (g.ty j) t = ObjectShape.opening g.records (g.ty j) t := by
    simp only [ObjectShape.opening,ObjectShape.layoutOf,ObjectShape.byteLayoutOf,ObjectShape.ofType_lookup lookup]
  rw [←same,build]
  rfl

private theorem Matched.opening (m : Matched d g) (lookup : SameLookup rs g.records) :
    Ensures (Typing.HasOperands g) (openView rs d a b offset count ints) := by
  unfold openView
  operandsOf m
  operandShape
  apply opens lookup <;> first | assumption | simp_all

theorem Matched.arrays (m : Matched d g) (lookup : SameLookup p.records g.records) :
    Ensures (Typing.HasOperands g) (resolveArrayOp p d words) := by
  opcodeCases resolveArrayOp
  case fallback => exact ensures_throw _
  case view_open | view_int_bytes => exact m.opening lookup
  case slice_table =>
    operandsOf m
    exact m.table ⟨by assumption,by assumption⟩ ⟨by assumption,by assumption⟩ (by assumption)
  case slice_open =>
    operandsOf m
    operandShape
    apply opensSlice <;> assumption
  case array_len =>
    operandsOf m
    operandShape
    apply widthOfArray <;> assumption
  all_goals operandsOf m
    (Check.prefixCell => apply through m.prefixCell; rintro ⟨_,_,_⟩ ⟨_,_⟩)
  all_goals directOperands
  all_goals first
    | exact ObjectShape.selected lookup (by assumption)
    | exact ObjectShape.described lookup (by assumption)

end Vive.Core.Check.OperandScope
