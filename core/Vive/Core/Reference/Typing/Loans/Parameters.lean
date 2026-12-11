-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Formals
import Vive.Core.Reference.Typing.Collections
import Vive.Core.Reference.Typing.Dense
import Vive.Core.IR.Object.Proof

/-! Typing excludes any replacement, move or disposal of a live borrowed formal. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

variable {g : Env} {i : Nat}

def Captures (op : Op) (i : Nat) : Prop := match op with
  | .drop src => i = src
  | .pack _ fields | .inject _ _ fields => i ∈ fields
  | _ => False

def depends (rs : List Record) (t : Ty) := t.isLoan || ((t matches .named ..) && (t.scopedRoots? rs).isSome)

private theorem independent (ty : Formed (findDecl? rs Record.name) ps false t) : depends rs t = false := by
  simp [depends,ty.noLoan,ty.unscoped]

def Transfers (op : Op) (i : Nat) := match op with
  | .move src _ | .unpack src _ | .caseOf src _ _ false | .exchangeField _ _ _ src => i = src
  | _ => False

theorem consuming (sig : Signature g)
    (loan : depends g.records (g.ty i)) (types : HasOperands g op) (ran : runOp policy s m op = .ok out)
    (hit : (.take,i) ∈ (operands op).1 ∨ (.update,i) ∈ (operands op).1 ∧ mutates op .update) : Captures op i ∨ Transfers op i := by
  have bounds := types.2.1
  have shape := types.1
  cases op <;> try contradiction
  case' scalar _ expr => cases expr
  case' caseOf _ _ _ b => cases b
  case' openWindow w => obtain ⟨_,_,_,_,series⟩ := w; cases series
  case' host h | object h | destination h => cases h
  case' returnOctets _ _ edit | object.restore _ _ _ _ edit => cases edit
  all_goals
    dsimp only [mutates] at hit
    operand_facts at hit
    try simp [Option.mapM,StateT.run_bind,StateT.run_pure,recordArg_run] at hit
  all_goals
    dsimp only [Shape,Object,Destination] at shape
    try subst i
  case pack | inject => exact .inl hit
  case drop => exact .inl rfl
  case object.openPrefix | object.closePrefix =>
    obtain ⟨_,_,l,r⟩ := shape
    first | rw [l] at loan | rw [r] at loan
    contradiction
  case object.popPrefix =>
    obtain ⟨_,ty⟩ := pop_prefix_type (g := g) shape
    rw [ty] at loan; contradiction
  case cellStorage dst src narrow =>
    obtain ⟨_,_,source,_⟩ := shape
    rw [source] at loan
    cases narrow <;> contradiction
  case move | unpack | caseOf.false => exact .inr rfl
  case compactClose =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp shape.2
    rw [←eq] at loan
    contradiction
  case' smove =>
    obtain ⟨shape,same⟩ := shape
    rcases hit with rfl | rfl
    all_goals try rw [←same] at loan
  case' exchangeField =>
    rcases hit with e | e <;> subst i
    · exact .inr rfl
    · replace shape := shape.2.1
      split at shape <;> first | contradiction | rename_i eq; rw [eq] at loan; contradiction
  case' destination.finish | destination.cancel | copyFromSlice | appendSlice | compactOpen =>
    replace shape := shape.1
  all_goals try solve
    | rw [shape] at loan; contradiction
    | split at shape <;> first | contradiction | rename_i eq; rw [eq] at loan; contradiction
  all_goals operand_facts at bounds
  case' destination.fill =>
    replace shape := shape.2
    replace bounds := bounds.2.1
  case' exchange =>
    replace bounds := bounds.2
    rcases (exchange_types types.1).1 with ⟨_,eq⟩ | ⟨_,eq⟩ | eq <;> replace shape := eq
  case' object.pushPrefix | put | sput | compactKeep | cellNew => replace bounds := bounds.2
  all_goals try rcases hit with e | e <;> subst i
  all_goals
    first
    | rw [shape] at loan; contradiction
    | have ty := (sig.declared bounds).1
      rw [shape] at ty
      cases ty
      rename_i child
      rw [independent child] at loan
      contradiction

theorem captures (sig : Signature g) (nom : ∀ r ∈ g.records, Nominal g.records r)
    (loan : (g.ty i).isLoan) (types : HasOperands g op) (ran : runOp policy s m op = .ok out)
    (hit : (.take,i) ∈ (operands op).1 ∨ (.update,i) ∈ (operands op).1 ∧ mutates op .update) : Captures op i := by
  obtain found | transfer := consuming sig (Bool.or_eq_true_iff.mpr (.inl loan)) types ran hit
  · exact found
  have bounds := types.2.1
  have shape := types.1
  cases op <;> try exact False.elim transfer
  case' caseOf _ _ _ borrowed => cases borrowed <;> try exact False.elim transfer
  all_goals dsimp only [Transfers] at transfer; subst i; dsimp only [Shape] at shape
  case move => rw [loan_borrowed loan] at shape; simp at shape
  case unpack => rw [fields_own shape.2] at loan; contradiction
  case caseOf => rw [payload_owns shape.2] at loan; contradiction
  case exchangeField =>
    operand_facts at bounds
    rw [exchange_field sig nom bounds.2 types.1] at loan
    contradiction

private theorem no_action (sig : Signature g) (nom : ∀ r ∈ g.records, Nominal g.records r)
    (given : Input g i) (orig : f[i]? = some .live) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out)
    (hit : (.take,i) ∈ (operands op).1 ∨ (.update,i) ∈ (operands op).1 ∧ mutates op .update) : False := by
  have loan := given.kind
  have used := captures sig nom loan types ran hit
  have bounds := types.2.1
  have shape := types.1
  cases op <;> try exact used
  all_goals operand_facts at bounds; dsimp only [Captures] at used; try subst i
  case pack =>
    exact unconsumed sig nom bounds.2 (.inl shape.2) reads.2.2.2.1 loan orig used
  case inject =>
    exact unconsumed sig nom bounds.2 (.inr ⟨_,shape.2⟩) reads.2.2.2.1 loan orig used
  case drop =>
    rcases shape (loan_borrowed loan) with late | scoped_
    · have early := given.formal; omega
    · simp [given.bare] at scoped_

theorem Input.avoids (given : Input g i) (sig : Signature g) (nom : ∀ r ∈ g.records, Nominal g.records r)
    (orig : f[i]? = some .live) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) : Avoids i op := by
  rintro ⟨r,j⟩ port change eq
  dsimp only at eq
  subst j
  have permission := (reads.2.1 _ port).1
  cases r <;> try contradiction
  case take => exact no_action sig nom given orig types reads ran (.inl port)
  case update => exact no_action sig nom given orig types reads ran (.inr ⟨port,change⟩)
  case clear =>
    rcases permission with ends | ⟨forget,_⟩
    · cases op <;> try exact Bool.false_ne_true ends
      operand_facts at port
      have late := (types.1 i (by simpa using port)).1
      have early := given.formal
      omega
    · rw [given.retain] at forget; contradiction
  case write =>
    by_cases back : restoresOctets op
    · cases op <;> try exact Bool.false_ne_true back
      · rename_i obj
        cases obj <;> try exact Bool.false_ne_true back
        rename_i edit
        cases edit <;> operand_facts at port
        subst i
        have loan := given.kind
        have owned := Ty.elementLoan_owned types.1.1 types.1.2.symm
        rw [loan] at owned
        contradiction
      rename_i edit
      cases edit <;> operand_facts at port
      subst i
      have loan := given.kind
      rw [mutable_lender types.1] at loan
      contradiction
    · simp [Access,back,Holds,given.retain,orig] at permission

theorem Input.primitive (given : Input g i) (sig : Signature g) (nom : ∀ r ∈ g.records, Nominal g.records r)
    (orig : f[i]? = some .live) (types : HasOperands g op) (reads : Reads g (retire g f op) op)
    (ran : runOp policy s m op = .ok out) :
    (result g (retire g f op) op out.ok)[i]? = some .live ∧ out.slots[i]? = s[i]? := by
  have before := (retire_kept (op := op) given.bare).trans orig
  have free := given.avoids sig nom before types reads ran
  exact ⟨(context_kept i free ran).trans before,physical i free ran⟩

end Vive.Core.Reference.Typed.Loans
