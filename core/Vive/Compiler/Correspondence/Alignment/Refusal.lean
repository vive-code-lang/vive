-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Graph
import Vive.Core.Reference.CallFrame
import Vive.Core.CallFrame.Outcomes

/-! Relate the refusal edges used by the alignment to primitive,
    window, provider and local return failures in Reference. -/
namespace Vive.Compiler.Correspondence.Alignment
open Core Reference
variable {p q : Checked} {a b : CheckedProc}

theorem refused (ran : runOp policy slots m op = .ok e) (fail : e.ok = false) :
    refusal p q op = true := by
  have possible := (CallFrame.ordinary ran).resolve_left (by simp [fail])
  unfold refusal
  split <;> first | exact possible | rfl | cases ran

theorem preflight (bad : prepareCall slots args ws = .ok none) :
    refusal p q (.call name ts args ws) = true := by
  cases ws
  · simp [prepare_empty] at bad
  · rfl

theorem foreign (found : p.findProc? n = some a) (leaf : a.decl.nativeLeaf = some op) :
    refusal p q (.call n ts args ws) = true := by
  cases ws
  · simp only [refusal,found]; cases q.findProc? n <;> simp [leaf]
  · rfl

def canFail (a b : CheckedProc) := (.ret false : Instr) ∈ a.code ∧ (.ret false : Instr) ∈ b.code

theorem canFail.refusal (returned : canFail a b) (left : p.findProc? n = some a)
    (right : q.findProc? n = some b) : refusal p q (.call n ts args ws) = true := by
  have holds (d : CheckedProc) (hit : (.ret false : Instr) ∈ d.code) :
      d.code.any (· matches .ret false) = true :=
    Array.any_eq_true'.mpr ⟨_,hit,rfl⟩
  cases ws
  · simp only [Alignment.refusal,left,right,Bool.or_eq_true,Bool.and_eq_true]
    exact .inr ⟨holds a returned.1,holds b returned.2⟩
  · rfl

theorem localRefusal {pc : Nat} (found : p.findProc? n = some a) (ret : a.code[pc]? = some (.ret false)) :
    refusal p p (.call n ts args ws) = true :=
  canFail.refusal ⟨Array.mem_of_getElem? ret,Array.mem_of_getElem? ret⟩ found found

end Vive.Compiler.Correspondence.Alignment
