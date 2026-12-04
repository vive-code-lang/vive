-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.ReadStep

/-! Physical operands with no byte-field or extent substitution
    retain their words when byte layouts are in scope. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Vive.Source (statement)

def Unadjusted (ws : List String) :=
  ws.headD "" ∉ ["bytes.read","bytes.write"] ∧ ws.tail.any ByteFields.isExtent = false

private theorem args (h : Unadjusted (cmd :: xs)) : ByteFields.operands? ls recv cmd xs = .ok none := by
  have off : xs.any ByteFields.isExtent = false := h.2
  unfold ByteFields.operands?
  simp only [off,Bool.false_eq_true,↓reduceIte,pure_bind]
  unfold ByteFields.fieldArgs?
  split <;> first | rfl | simp [Unadjusted] at h

theorem layout (text : ln.content = .text ln.words) (h : Unadjusted (statement ln.words).2) :
    ByteFields.resolveLine ls recv ln = .ok ln := by
  simp only [ByteFields.resolveLine,text,ByteFields.resolveText]
  cases src : ln.words with
  | nil => rfl
  | cons f rest =>
    cases end_ : f.endsWith ":"
    · have free : Unadjusted (f::rest) := by simpa [src,statement,end_] using h
      simp [end_,args free,bind,Except.bind,pure,Except.pure]
    · have free : Unadjusted rest := by simpa [src,statement,end_] using h
      cases rest with
      | nil => simp [end_,pure,Except.pure]
      | cons cmd more => simp [end_,args free,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Original
