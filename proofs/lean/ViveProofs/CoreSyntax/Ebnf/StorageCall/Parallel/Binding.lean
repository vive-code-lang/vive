-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Read
import ViveProofs.CoreSyntax.Dispatch.Binding

/-! A worker's capture arrives as a structured invocation at
    its designated edge. Only an entirely omitted parallel cut
    uses implicit caller formals. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line)
open Vive.Source (Invocation)
open Vive.Frontend.Body (parallelCut)

theorem explicit (written : partitioned = true ∨ args ≠ []) :
    parallelCut partitioned args = ⟨some (Dispatch.operands args),Call.grants args⟩ := by
  have use_ : (partitioned || !args.isEmpty) = true := by
    rcases written with rfl | h <;> simp_all
  rw [parallelCut,use_]
  exact Call.explicit args

theorem binding_iff (written : partitioned = true ∨ args ≠ []) :
    (parallelCut partitioned args).bind name locals arity = .ok xs ↔ xs.length = arity ∧ xs = Dispatch.operands args := by
  rw [explicit written,Call.bind_iff]
  simp [eq_comm]

theorem grants_only (written : partitioned = true ∨ args ≠ []) (only : Call.places args = []) :
    (parallelCut partitioned args).bind name locals arity = .ok xs ↔ xs = [] ∧ arity = 0 := by
  rw [binding_iff written]
  simp [Dispatch.operands,Call.explicitSlots,only]
  constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem omitted : (parallelCut false []).bind name locals arity = .ok xs ↔
    arity ≤ locals.length ∧ xs = locals.take arity :=
  Dispatch.tail_iff (bad:="")

def Installed (out : Proc) (index : Nat) (call : Invocation) :=
  ∃ row, out.body[index]? = some row ∧ row.content.call? = .ok (some call)

theorem Produced.invoked (h : Produced resolve ln p out) (at_ : (p.steps ln.totalFork)[i]? = some (.invoke call)) :
    Installed out (p.proc.body.size+i) call := by
  have index := congrArg (fun xs => xs[p.proc.body.size+i]?) h.content.1
  dsimp only at index
  rw [List.getElem?_append_right (by simp),List.length_map,Array.length_toList,Nat.add_sub_cancel_left,at_,
    List.getElem?_map,Array.getElem?_toList] at index
  obtain ⟨row,found,same⟩ := Option.map_eq_some.mp index
  exact ⟨row,found,by rw [same]; rfl⟩

theorem Produced.workers (h : Produced resolve ln p out) :
    Installed out (p.proc.body.size+1) (p.leftCall ln.totalFork) ∧
      Installed out (p.proc.body.size+2) (p.rightCall ln.totalFork true) ∧
      Installed out (p.proc.body.size+3) (p.rightCall ln.totalFork false) :=
  ⟨h.invoked rfl,h.invoked rfl,h.invoked rfl⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
