-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Views
import ViveProofs.Renderer.Views.ABI.Inputs

/-! Interpret each public C operand as the corresponding lexical
    argument. Views retain their allocation, starting offset and
    length. The declaration determines permission to write. -/
namespace ViveProofs.Renderer.Views.Document
open Vive Vive.Core Reference Native
open Compiler.Correspondence.Lexical
open Borrowed (Actual Carrier)
open C.Views.Public (Wrapper)
open ABI (Caller Operands)
variable {w : Wrapper} {q : CheckedProc} {h : Caller} {m : Memory}

def argument : C.Views.Value → Actual
  | .word x | .loan _ x => .word x
  | .view d => .view (.bytes (ABI.viewOf d))

def arguments (h : Caller) := h.inputs.map argument

private theorem encodes (x : C.Views.Value) : (argument x).encode = ABI.logical x := by cases x <;> rfl

@[simp] theorem length_args : (arguments h).length = h.inputs.length := List.length_map _

theorem launch : Borrowed.callArgs (arguments h) width = h.logical width := by
  simp [Borrowed.callArgs,ABI.Caller.logical,arguments,Function.comp_def,encodes]

private theorem carrier (kind : ViewC.kind? ty = some k) (accepts : ABI.Accepts m k actual) :
    Carrier.read ty = (argument actual).carrier := by
  unfold ViewC.kind? at kind
  split at kind <;> cases kind <;> cases actual <;> first | rfl | contradiction

theorem aligned (sig : ABI.Signature q.decl w) (operands : Operands w h m) : Borrowed.aligned q (arguments h) := by
  unfold Borrowed.aligned Borrowed.inputTypes
  rw [sig.active]
  have length : w.inputs.length ≤ q.decl.args.length := by rw [sig.arity]; omega
  apply List.ext_getElem (by simp [Nat.min_eq_left length,operands.size])
  intro i _ right
  have mem : i < h.inputs.length := by simpa using right
  have param : i < w.inputs.length := operands.size ▸ mem
  have mode := List.getElem?_eq_getElem param
  have actual := List.getElem?_eq_getElem mem
  obtain ⟨_,hit,_,ty⟩ := sig.input _ _ mode
  have typed := carrier ty (operands.supplied _ _ _ mode actual)
  simpa [arguments,(List.getElem?_eq_some_iff.mp hit).2] using typed

theorem width (sig : ABI.Signature q.decl w) : resultWidth q = w.outputs.length := sig.inactive

end ViveProofs.Renderer.Views.Document
