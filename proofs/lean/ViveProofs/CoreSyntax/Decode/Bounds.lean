-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Words
import ViveProofs.CoreSyntax.Decode.Lookup

/-! Every destination in a decoded instruction is in the body when
    named addresses are in range and the fallthrough boundary fits.
    This includes stored edges that the operation cannot take. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Check (resolveLine)

def LabelBounds (labels : Labels) (limit : Nat) := ∀ name dest, Label labels name dest → dest < limit

def Bounded (limit : Nat) : Instr → Prop
  | .ret _ | .fault => True
  | .jump dest => dest < limit
  | .step _ yes no => yes < limit ∧ no < limit

theorem index_bounds (fits : ∀ addr ∈ labels, addr.2 < limit) : LabelBounds (index labels) limit :=
  fun _ _ h => fits _ h.mem

theorem Connected.bounded (h : Connected labels size pc op edge ins)
    (names : LabelBounds labels limit) (fits : size ≤ limit) : Bounded limit ins := by
  obtain ⟨_,_,e,rfl⟩ := h
  exact e.bounded names (fun _ next => Nat.lt_of_lt_of_le next.2 fits)

theorem Control.bounded (h : Control (Label labels) words ins) (names : LabelBounds labels limit) :
    Bounded limit ins := by
  cases h with
  | ok | err | fault => trivial
  | jump h => exact names _ _ h
  | branch yes no => exact ⟨names _ _ yes,names _ _ no⟩

theorem resolve_bounded (ok : resolveLine p scope labels size pc line prepared = .ok ins)
    (names : LabelBounds labels limit) (fits : size ≤ limit) : Bounded limit ins := by
  have resolved := resolveLine_iff.mp ok
  cases prepared with
  | some pair => obtain ⟨_,_⟩ := pair; exact Connected.bounded resolved names fits
  | none =>
    rcases resolved with direct | ⟨_,_,_,_,_,_,edge⟩
    · exact direct.bounded names
    · exact edge.bounded names fits

theorem Bounded.successor (h : Bounded limit ins) (mem : dst ∈ ins.successors) : dst < limit := by
  cases ins with
  | fault | ret _ => cases mem
  | jump dest => simpa [Instr.successors,Instr.edges] using (List.mem_singleton.mp mem ▸ h)
  | step op yes no =>
    rcases h with ⟨s,f⟩
    cases fail : op.canTakeFailure <;> simp [Instr.successors,Instr.edges,fail] at mem
    · exact mem ▸ s
    · rcases mem with rfl | rfl <;> assumption

/-- In the initial body address space, a direct jump resolves exactly
    to the end of the emitted prefix that precedes its source label. -/
theorem jump_position_iff (empty : p.labels = []) (h : Vive.Frontend.Body.read resolve records fields loc p raw = .ok q)
    (src : line.words = ["jump",name]) (valid : Header.Name name) :
    resolveLine program scope (index q.labels) q.body.size pc line none = .ok (.jump target) ↔
      Body.Position resolve records fields (Vive.Frontend.Body.start p) raw.toList name target := by
  rw [jump_iff src,← position_iff empty h valid]
  simp

end ViveProofs.CoreSyntax.Decode
