-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Issuance
import Vive.Core.Reference.Typing.Loans.Results
import Vive.Core.Reference.FrameOccupancy.Moving

/-! A surviving read keeps its parents when neither its descriptor
    nor their slots are reissued. Ordinary occupancy protects those
    parents from capture. Release checks use the resulting frame. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
variable {g : Env} {f : Frame} {i j : Nat} {op : Op}

/-- The operations whose proof consumes stored field ancestry. -/
def payloads (g : Env) (op : Op) : List Nat := match op with
  | .pack _ ids => if partitioned g op then ids else []
  | .unpack _ ids | .caseOf _ _ ids false => ids
  | _ => []

def Direct (g : Env) (op : Op) := ∀ i ∈ payloads g op, readType (g.ty i) = false

instance : Decidable (Direct g op) := by unfold Direct; infer_instance

private theorem Direct.partition (d : Direct g op) (r : readType (g.ty i))
    (acts : Issues op i ∨ Captures op i) : partitioned g op = false := by
  cases op <;> try rfl
  case unpack a ids =>
    obtain ok | bad := acts
    · have no := d i ok
      rw [no] at r
      contradiction
    contradiction
  case pack a ids =>
    obtain bad | ok := acts
    · contradiction
    cases p : partitioned g (.pack a ids)
    · rfl
    have no := d i (by simpa [payloads,p] using ok)
    rw [no] at r
    contradiction

theorem Issues.port (h : Issues op i) : written op i := by
  cases op <;> try contradiction
  case' caseOf _ _ _ b => cases b
  case' borrow _ _ p => obtain ⟨b,fs⟩ := p; cases b
  all_goals unfold written; operand_facts at ⊢; simpa [Issues] using h

theorem Captures.port (h : Captures op i) : (.take,i) ∈ (operands op).1 := by
  cases op <;> try contradiction
  all_goals operand_facts at ⊢; simpa [Captures] using h

theorem Rule.creation (rule : Rule g f op) (d : Direct g op) (kind : readType (g.ty i))
    (issue : Issues op i) : Available f i ∧ f[i]? = some .vacant := by
  have normal := d.partition kind (.inl issue)
  have read := (rule.reads.2.1 _ issue.port).1
  have fresh : restoresOctets op = false := by cases op <;> first | contradiction | rfl
  have required := rule.mandatory i (rule.types.2.1 _ issue.port) (read_loan kind)
  simpa only [Access,fresh,normal,required,Bool.false_eq_true,↓reduceIte,false_or,false_and,or_false,Holds] using read

theorem Rule.available (rule : Rule g f op) (d : Direct g op) (kind : readType (g.ty i))
    (acts : Issues op i ∨ Captures op i) : Available f i := by
  have normal := d.partition kind acts
  obtain issue | cap := acts
  · exact (rule.creation d kind issue).1
  have read := (rule.reads.2.1 _ cap.port).1
  simpa only [Access,normal,Bool.false_eq_true,false_or] using read.2

theorem Rule.closed (rule : Rule g f op) (closure : Closes op j) : Available (result g f op true) j := by
  cases op <;> try contradiction
  exact rule.reads.2.2.2 j closure

theorem unavailable (member : j ∈ parents f i) (h : Available f j) : False := by
  cases at_ : f[i]? with
  | none => simp [parents,at_,SlotState.parents] at member
  | some v =>
    have hit : v ∈ f.toList := List.mem_of_getElem? (by simpa using at_)
    obtain ⟨_,bad,_⟩ := h v hit (by simpa [parents,at_] using member)
    contradiction

theorem Rule.parent (rule : Rule g f op) (d : Direct g op) (ran : runOp policy s m op = .ok out)
    (kind : readType (g.ty j)) (old : j ∈ parents f i) (post : j ∈ parents (result g f op true) i) :
    out.slots[j]! = s[j]! := by
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join]
  congr 1
  apply physical j (rule.keeps kind ran ?_) ran
  rintro (issue | cap | closed)
  · exact unavailable old (rule.available d kind (.inl issue))
  · exact unavailable old (rule.available d kind (.inr cap))
  · exact unavailable post (rule.closed closed)

private theorem packed {s : Slots} {ids : List Nat} (distinct : (dest :: ids).Nodup) (mem : i ∈ ids) :
    ((moveArgs s ids).set! dest value)[i]! = none := by
  have diff : dest ≠ i := by rintro rfl; exact (List.nodup_cons.mp distinct).1 mem
  rw [Ownership.set_other _ _ diff,Ownership.move_at,if_pos mem]

theorem removed (shape : Shape g op) (h : Captures op i ∨ Closes op i)
    (ran : runOp policy s m op = .ok out) : out.slots[i]! = none := by
  obtain capture | close := h
  · cases op <;> try contradiction
    all_goals obtain ⟨_,_,done⟩ := Result.bind_ok ran; cases done
    all_goals first
      | exact packed shape.1 capture
      | cases capture; exact (Ownership.move_at s [_] _).trans (if_pos (by simp))
  cases op <;> try contradiction
  cases Except.ok.inj ran
  exact (Ownership.move_at s _ i).trans (if_pos close)

theorem Links.inherited (links : Links g f s) (rule : Rule g f op) (d : Direct g op)
    (ran : runOp policy s m op = .ok out) (old : ¬Issues op i) : Link g (result g f op true) out.slots i := by
  intro kind present value hit base scope
  have unchanged : ¬Changes op i := by
    rintro (issue | taken)
    · exact old issue
    rw [removed rule.types.1 taken ran] at hit
    contradiction
  have access := rule.keeps kind ran unchanged
  have ps : parents (result g f op true) i = parents f i := by
    unfold parents
    rw [context_kept i access ran]
  have held : s[i]! = some value := by
    simpa only [CallInventory.value_eq_join,physical i access ran] using hit
  rw [ps] at present scope
  apply links i kind present value held base
  apply scope.transfer
  intro j mem read v prior
  exact (rule.parent d ran read mem (ps.symm ▸ mem)).trans prior

end Vive.Core.Reference.Typed.Loans
