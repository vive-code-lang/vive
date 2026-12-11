-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Qualified
import ViveProofs.CoreSyntax.Header.Names

/-! The source forms of standard operations before indexed name
    resolution. Each listed shape has a successful lowering in a
    suitable scope, and any successful reading with ordinary slot
    names has one of these shapes. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.Primitives (lower)
open Header (Name)

def slotCommands := ["channel.send","channel.recv","channel.try-send","channel.try-recv"]

def commands := ["channel.close-tx","channel.close-rx","channel.peer-closed",
  "publication.acquire","publication.read","transaction.poll-cancel","transaction.submit",
  "transaction.reconcile","transaction.abandon","transaction.finish-applied","transaction.finish-unapplied"]

inductive Form : List String → Prop where
  | slot (op : k ∈ slotCommands) (arg : Name n) : Form [k,n]
  | publish (literal : Text.Natural text v) : Form ["publication.publish",text]
  | action (op : k ∈ commands) : Form [k]

def Operand (words : List String) := ∀ k n, words = [k,n] → k ∈ slotCommands → Name n

def Names (xs : List String) := ∀ n ∈ xs, Name n

private theorem indexed (h : Index slots w i) : w ∈ slots := by
  obtain ⟨lt,eq,_⟩ := h
  exact eq ▸ List.getElem_mem lt

theorem Command.form (h : Command slots ws op) (valid : Operand ws) : Form ws := by
  obtain ⟨lib,verb,args,rfl,rule⟩ := h
  cases rule
  case publish x => exact .publish x
  case channel one =>
    cases one
    case send | recv | trySend | tryRecv => exact .slot (by decide) (valid _ _ rfl (by decide))
    all_goals exact .action (by decide)
  all_goals exact .action (by decide)

theorem Command.operand_of_mem (h : Command slots ws op) (names_ : ∀ n ∈ ws, n ∈ slots → Name n) : Operand ws := by
  obtain ⟨lib,verb,args,rfl,rule⟩ := h
  intro k n eq who
  cases rule
  case channel one =>
    cases one <;> cases eq
    all_goals exact names_ _ (by simp) (indexed (by assumption))
  case publish =>
    cases eq
    exact False.elim (absurd who (by decide))
  all_goals cases eq

theorem Command.operand (h : Command slots ws op) (names_ : Names slots) : Operand ws :=
  h.operand_of_mem (fun n _ => names_ n)

private theorem slot (key : k ∈ slotCommands) (n : String) : ∃ op, Command [n] [k,n] op := by
  have index : Index [n] n 0 := ⟨by simp,rfl,by simp⟩
  simp only [slotCommands,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl | rfl | rfl | rfl
  · exact ⟨_,.channel,"send",[n],rfl,.channel (.send index)⟩
  · exact ⟨_,.channel,"recv",[n],rfl,.channel (.recv index)⟩
  · exact ⟨_,.channel,"try-send",[n],rfl,.channel (.trySend index)⟩
  · exact ⟨_,.channel,"try-recv",[n],rfl,.channel (.tryRecv index)⟩

private theorem single (key : k ∈ commands) : ∃ op, Command [] [k] op := by
  simp only [commands,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,.channel,"close-tx",[],rfl,.channel .closeTx⟩
  · exact ⟨_,.channel,"close-rx",[],rfl,.channel .closeRx⟩
  · exact ⟨_,.channel,"peer-closed",[],rfl,.channel .peerClosed⟩
  · exact ⟨_,.publication,"acquire",[],rfl,.acquire⟩
  · exact ⟨_,.publication,"read",[],rfl,.read⟩
  · exact ⟨_,.transaction,"poll-cancel",[],rfl,.cancel⟩
  · exact ⟨_,.transaction,"submit",[],rfl,.submit⟩
  · exact ⟨_,.transaction,"reconcile",[],rfl,.reconcile⟩
  · exact ⟨_,.transaction,"abandon",[],rfl,.abandon⟩
  · exact ⟨_,.transaction,"finish-applied",[],rfl,.applied⟩
  · exact ⟨_,.transaction,"finish-unapplied",[],rfl,.unapplied⟩

theorem Form.realizable (h : Form ws) : ∃ slots op, Names slots ∧ Command slots ws op := by
  cases h with
  | @slot k n key valid =>
    obtain ⟨op,cmd⟩ := Protocol.slot key n
    exact ⟨[n],op,by simp [Names,valid],cmd⟩
  | @publish text val num =>
    exact ⟨[],_,by simp [Names],.publication,"publish",[text],rfl,.publish num⟩
  | action key =>
    obtain ⟨op,cmd⟩ := single key
    exact ⟨[],op,by simp [Names],cmd⟩

theorem form_iff : Form ws ↔ ∃ slots op, Names slots ∧ lower Library.all slots ws = .ok op := by
  constructor
  · intro h
    obtain ⟨slots,op,valid,cmd⟩ := h.realizable
    exact ⟨slots,op,valid,lower_iff.mpr ⟨cmd,by cases op.library <;> simp [Library.all]⟩⟩
  · rintro ⟨slots,op,valid,ok⟩
    have cmd := (lower_iff.mp ok).1
    exact cmd.form (cmd.operand valid)

end ViveProofs.CoreSyntax.Protocol
