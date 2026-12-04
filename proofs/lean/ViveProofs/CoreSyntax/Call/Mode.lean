-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import ViveProofs.Text.Prefix

/-! The four direct call forms have the same operand positions. -/
namespace ViveProofs.CoreSyntax.Call

def Direct (op : String) :=
  op ∈ ["call","tail","call.isolated"] ∨ ∃ suffix, op.toList = "call.permit[".toList ++ suffix

theorem direct_iff : Vive.Source.Call.direct w ↔ Direct w := by
  rw [Vive.Source.Call.direct,Bool.or_eq_true,List.contains_iff_mem,Text.startsWith_iff]; rfl

theorem Direct.different (h : Direct op) (w : String) (no : w ∉ ["call","tail","call.isolated"])
    (prefix_ : w.toList.take 12 ≠ "call.permit[".toList) : op ≠ w := by
  intro e
  rw [e] at h
  rcases h with mem | ⟨_,end_⟩
  · exact no mem
  · exact prefix_ (by rw [end_]; rfl)

theorem not_direct (w : String) (no : w ∉ ["call","tail","call.isolated"])
    (prefix_ : w.toList.take 12 ≠ "call.permit[".toList) : ¬Vive.Source.Call.direct w :=
  fun h => (direct_iff.mp h).different w no prefix_ rfl

end ViveProofs.CoreSyntax.Call
