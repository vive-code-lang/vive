-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve
import ViveProofs.CoreSyntax.Types.Expression

/-! A layout query keeps its written type and uses the type resolved in
    the declaring scope. Its only action is to assign a word literal. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Vive.Source (LayoutQuery)
open Check (OperandScope resolveTypedOp resolveOp)

def Layout (ws : List String) := ∃ q : LayoutQuery, ∃ dst arg, ws = [q.op,dst,arg]

def Measurement (rs : List Record) (s : OperandScope) (types : Option (List Ty))
    (q : LayoutQuery) (dst arg : String) (op : Op) :=
  ∃ tree t v i, Types.Form arg tree ∧ types = some [t] ∧
    Typing.Formed (findDecl? rs Record.name) s.decl.params false t ∧
    TypeLayout.measure rs t q = .ok v ∧ s.typed dst .word = .ok i ∧ op = .set i (.lit v)

theorem ordinary (h : ¬Layout ws) : resolveTypedOp p s ws types = resolveOp p s ws := by
  unfold resolveTypedOp
  simp only [pure_bind]
  split
  case h_2 => rfl
  split
  case h_2 => rfl
  rename_i q read
  exfalso
  apply h
  rw [LayoutQuery.fromOp?_iff.mp read]
  exact ⟨q,_,_,rfl⟩

theorem unmeasured (h : LayoutQuery.fromOp? (ws.headD "") = none) :
    resolveTypedOp p s ws types = resolveOp p s ws :=
  ordinary (by rintro ⟨q,_,_,rfl⟩; cases q <;> contradiction)

theorem layout_iff (q : LayoutQuery) :
    resolveTypedOp p s [q.op,dst,arg] types = .ok op ↔ Measurement p.records s types q dst arg op := by
  have known := LayoutQuery.fromOp?_iff.mpr (rfl : q.op = q.op)
  simp only [resolveTypedOp,known,Header.bind_iff,pure_bind,Types.read_iff]
  unfold Measurement
  constructor
  · rintro ⟨tree,parsed,body⟩
    split at body
    case h_2 => contradiction
    simp only [Header.bind_iff,pure,Except.pure,Except.ok.injEq] at body
    obtain ⟨_,valid,v,actual,i,place,rfl⟩ := body
    exact ⟨tree,_,v,i,parsed,rfl,(Check.validTy_iff p).mp valid,actual,place,rfl⟩
  · rintro ⟨tree,t,v,i,parsed,rfl,valid,actual,place,rfl⟩
    refine ⟨tree,parsed,?_⟩
    simp [(Check.validTy_iff p).mpr valid,actual,place,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Decode
