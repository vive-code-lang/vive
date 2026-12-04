-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Shapes
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Source

/-! A physical instruction can be an ordinary Core command, a
    storage call or a typed operation with its continuation. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Grammar (Rules)
open CoreSyntax.StorageOp (Form)

def operands (ws : List String) := ws.takeWhile StorageCall.operand

def targets (ws : List String) := ws.dropWhile StorageCall.operand

def Value (g : Rules) (ws : List String) := Form (operands ws) ∧ Accepts g tail_ (targets ws)

def Operation (g : Rules) (ws : List String) :=
  Value g ws ∨ Ordinary.Attached ws ∧ Accepts g (.ref "instruction") (ws.map (Ordinary.splitWord false)).flatten ∨
    StorageCall.Source g ws ∨ Accepts g (.seq (.ref "storage-request") tail_) ws

instance : Decidable (Value g ws) := by unfold Value; infer_instance
instance : Decidable (Operation g ws) := by unfold Operation; infer_instance

theorem Value.written (s : Link g) (v : Value g ws) : Written g primitive ws := by
  have body : Accepts g data (operands ws) := .left (s.values.form_iff.mpr v.1)
  have all := Grammar.Derives.seq body v.2
  rw [operands,targets,List.takeWhile_append_dropWhile] at all
  exact Written.ofTokens all

theorem Link.op (s : Link g) (h : Operation g ws) : Written g op ws := by
  refine Written.ref (s.forms "storage-instruction" instruction (by simp [shapes])) ?_
  rcases h with value | plain | special | request
  · exact (value.written s).right.right
  · have packed := Written.ofParts plain.2
    simp [List.map_map,Function.comp_def,Ordinary.split_packs] at packed
    exact packed.left
  · exact special.written.left.right
  · obtain ⟨_,_,rfl,cmd,edge⟩ := sequence.mp request
    have ok : Accepts g primitive _ := .seq (.right cmd) edge
    exact (Written.ofTokens ok).right.right

end ViveProofs.CoreSyntax.Ebnf.StorageProc
