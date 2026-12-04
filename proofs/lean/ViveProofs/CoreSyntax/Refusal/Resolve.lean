-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Refusal.Body
import ViveProofs.CoreSyntax.Decode.Body

/-! The original operation and a prepared propagating call have the
    same refusal edge semantics. Success falls through within the
    original body. The other edge reaches its shared refusal target. -/
namespace ViveProofs.CoreSyntax.Refusal
open Vive.Core
open Check (resolveLine refusalLabel Continuation)
open Decode (Connected Label)

theorem Target.named (h : Target d q dest) : Label (Decode.index q.labels) refusalLabel dest := by
  rw [Label,Decode.index_lookup]
  exact h.address

private theorem no_control (h : Operator words) : ¬Decode.Direct words := by
  rintro ⟨_,direct⟩
  cases direct <;> simp [Operator] at h

theorem direct_same (h : Decode.Direct line.words) : rewrite line = line :=
  rewrite_same fun req => no_control req.1 h

theorem rewrite_operation (ask : Request line) : ¬Decode.Direct (rewrite line).words := by
  obtain ⟨words,eq⟩ := ask.suffix
  rw [rewrite_words ask eq]
  apply no_control
  change Operator (words ++ ["else",refusalLabel])
  have head := ask.1
  rw [eq] at head
  cases words with
  | nil => simp [Operator]
  | cons _ _ => exact head

def Transfer (op : Op) (size pc target : Nat) (ins : Instr) :=
  op.mayFail = true ∧ pc+1 < size ∧ ins = .step op (pc+1) target

theorem propagate_iff (return_ : Label labels refusalLabel target) :
    Connected labels size pc op .propagate ins ↔ Transfer op size pc target ins := by
  constructor
  · rintro ⟨_,_,conn,rfl⟩
    cases conn with
    | propagate possible next dest =>
      obtain ⟨rfl,within⟩ := next
      cases Option.some.inj (dest.symm.trans return_)
      exact ⟨possible,within,rfl⟩
  · rintro ⟨fallible,within,rfl⟩
    exact ⟨_,_,.propagate fallible ⟨rfl,within⟩ return_,rfl⟩

private theorem otherwise_iff : Connected labels size pc op (.otherwise refusalLabel) ins ↔
    Connected labels size pc op .propagate ins := by
  constructor
  · rintro ⟨_,_,edge,rfl⟩
    cases edge with
    | otherwise allowed yes no => exact ⟨_,_,.propagate (allowed rfl) yes no,rfl⟩
  · rintro ⟨_,_,edge,rfl⟩
    cases edge with
    | propagate fallible yes no => exact ⟨_,_,.otherwise (fun _ => fallible) yes no,rfl⟩

theorem Request.physical (ask : Request line) (src : line.content = .text ws) :
    ∃ words, line.words = words ++ ["?"] ∧ ∀ w ∈ words, Decode.operand w := by
  have h := ask.2
  rw [src] at h
  obtain ⟨words,cut⟩ := h
  refine ⟨words,by simpa [Line.words,src,Vive.Source.Instruction.words] using cut.source,?_⟩
  intro w mem
  have ok := cut.items w mem
  simp [before] at ok
  simp [Decode.operand,ok]

theorem raw_iff (ask : Request line) (raw : line.words = words ++ ["?"])
    (place : ∀ w ∈ words, Decode.operand w) (return_ : Label labels refusalLabel target) :
    resolveLine p scope labels size pc (rewrite line) none = .ok ins ↔
      ∃ op, Decode.Primitive p scope words op line.literalTable ∧ Transfer op size pc target ins := by
  have split : Cut Decode.operand (rewrite line).words words (Continuation.otherwise refusalLabel).words := by
    rw [rewrite_words ask raw]
    exact ⟨rfl,place,by simp [Continuation.words,Decode.operand]⟩
  rw [Decode.operand_iff (rewrite_operation ask) split]
  have table : (rewrite line).literalTable = line.literalTable := by rw [rewrite_words ask raw]
  simp only [otherwise_iff,propagate_iff return_,table]

end ViveProofs.CoreSyntax.Refusal
