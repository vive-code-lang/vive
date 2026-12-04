-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Inventory

/-! The actual solver origin and binding type of every use added to the scalar index. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (CheckedFunction Token)

structure Bound (d : Document) (fn : CheckedFunction) (at_ : Pos) (s : Symbol) where
  line : Nat
  column : Nat
  token : Token
  type : Vive.Surface.Ty
  located : line ≠ 0
  separate : token.toSite.key ≠ fn.decl.name.toSite.key
  binding : fn.origins[(line,column)]? = some token
  typed : fn.bindings[(line,column)]? = some type
  site : d.pos line column = at_
  target : s.location = some (d.atToken token)
  name : s.name = token.text
  kind : s.kind = .variable
  spelling : s.typeName = type.spelling

abbrev lookup (p : Pos) (s : Symbol) (i : Index) := i.uses[p]? = some s

theorem scalarLocals {i : Index} {p : Pos} (hit : (i.scalarLocals fs).uses[p]? = some sym) :
    i.uses[p]? = some sym ∨ ∃ fn ∈ fs, Nonempty (Bound i.doc fn p sym) := by
  simp only [Index.scalarLocals,bind,pure,Id.instMonad,Id.run,←Array.forIn_toList,
    Std.HashMap.forIn_eq_forIn_toList] at hit
  refine origin (lookup p sym) hit ?_
  intro fn mem prior applied
  refine origin (lookup p sym) applied ?_
  rintro ⟨⟨line,column⟩,token⟩ has idx part
  simp only [Id.run] at part
  by_cases ignored : line = 0 ∨ token.toSite.key = fn.decl.name.toSite.key
  · simp only [Bool.or_eq_true,beq_iff_eq,ignored,↓reduceIte] at part
    exact .inl part
  simp only [Bool.or_eq_true,beq_iff_eq,ignored,↓reduceIte] at part
  obtain ⟨zero,separate⟩ := not_or.mp ignored
  cases ty : fn.bindings[(line,column)]? <;> rw [ty] at part
  · exact .inl part
  · rename_i t
    dsimp only at part
    split at part
    all_goals
      rcases inserted part with old | ⟨pos,eq⟩
      · exact .inl old
      · cases eq
        exact .inr ⟨fn,Array.mem_toList.mp mem,
          ⟨⟨line,column,token,t,zero,separate,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp has,ty,pos,rfl,rfl,rfl,rfl⟩⟩⟩


end Navigation

end ViveProofs.Diagnostics.Editor
