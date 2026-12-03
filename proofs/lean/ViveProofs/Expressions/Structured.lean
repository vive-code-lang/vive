-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Link
import ViveProofs.Surface.Frontend
import ViveProofs.Arithmetic.Packed.Evaluation

/-! The lexical statement certificate uses the source declaration retained
    at the selected root. It applies to standalone and packaged workers. -/
namespace ViveProofs.Expressions

open Vive.Core Vive.Compiler.Correspondence

/-- A packed operator evaluates operands in order, then computes the
    corresponding natural-number lane formula for the chosen width. -/
theorem packed_value (op : IR.LaneOp) (width : IR.LaneWidth) (lhs rhs : Lexical.Scalar) (vars : Lexical.Scope) :
    (Lexical.Scalar.wordOp (.lanes op width) lhs rhs).value vars =
      (lhs.eval vars).thenSome (fun a => (rhs.eval vars).thenSome fun b =>
        .done (some [(ViveProofs.Arithmetic.Packed.meaning op width a.toNat b.toNat).toUInt64])) := by
  simp only [Lexical.Scalar.value,Lexical.Scalar.eval,IR.Bin.eval,←ViveProofs.Arithmetic.Packed.eval_eq]
  simp

/-- Interpret the retained declarations, including recursively linked
    calls, in the selected graph. -/
def structuredProgram (t : ViveProofs.Surface.Selected input src catalog root) (form := Lexical.Interface.scalar) :
    Result (Lexical.ProgramCertificate catalog t.graph t.named root form) :=
  Lexical.certifyProgram catalog t.graph t.named root form

structure Structured (catalog : Catalog) (graph : Checked) (root : String) where
  source : Expression.Source
  proc : CheckedProc
  read : catalog root = .ok (some (.value source))
  selected : graph.findProc? root = some proc
  lexical : Lexical.Certificate source proc

def structured (t : ViveProofs.Surface.Selected input src catalog root) :
    Result (Structured catalog t.graph root) := do
  match h : catalog root, g : t.graph.findProc? root with
  | .ok (some (.value source)),some proc => return ⟨source,proc,h,g, ← Lexical.certify source proc⟩
  | .error e,_ => throw e
  | _,_ => throw s!"expected a selected value body for '{root}'"

open Reference in
/-- Each value or refusal in a terminating source execution is possible
    exactly when the selected worker has that result. Its guards, variables,
    conditions, and loops are interpreted in their lexical scope. -/
theorem Structured.returns (s : Structured catalog graph root) (arity : args.length = s.source.fn.params.size) :
    Lexical.Returns s.source args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (Lexical.start s.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[s.source.fn.params.size]? = some (value.map Value.word) := s.lexical.exec_iff arity

end ViveProofs.Expressions
