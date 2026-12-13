-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Links
import Vive.Core.Reference.Typing.Ownership.Host
import Vive.Core.Reference.Typing.Ownership.Scalar
import Vive.Core.Loans.Shared

/-! A typed operation can publish a reference or slice by a projection
    or by opening a stored payload. Scalar copies and unscoped
    container elements carry separate structural permissions. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

variable {g : Env} {i : Nat} {t : Ty}

structure Rule (g : Env) (f : Frame) (op : Op) : Prop where
  sig : Signature g
  fields : ∀ r ∈ g.records, Nominal g.records r
  types : HasOperands g op
  reads : Reads g f op
  mandatory : ∀ i, i < g.slots.size → (g.ty i).isLoan → forgettable (g.slot i) = false
  copy : ∀ t, (.copy,t) ∈ usedBy g op → t.isLoan = false

theorem Rule.ofSite (typed : WellTyped p root n) (reach : Reached p root n q pc) (site : q.code[pc]? = some (.step op y z)) :
    let g := env p q.decl n.plan
    Rule g (retire g (context n q pc).frame op) op := by
  have mem := (reachable_typed typed reach).1
  obtain ⟨types,reads⟩ := local_operands typed reach site
  refine ⟨(typed.atProc _ mem).1.1,typed.fields,types,reads,fun _ => protected_loan typed mem,?_⟩
  intro t used
  have granted := used_permission typed reach site used
  obtain ⟨_,ok,_⟩ := typed.permissions _ (Std.HashSet.mem_toList.mpr granted)
  cases t <;> first | rfl | contradiction

def Issues (op : Op) (i : Nat) : Prop := match op with
  | .object (.reborrow d _)
  | .borrow d .. | .borrowCell d .. | .openSlice d .. | .compactLast d _ | .host (.table d ..) => i = d
  | .unpack _ ids | .caseOf _ _ ids _ => i ∈ ids
  | _ => False

private theorem nonbyte (read : readType t) : t.isByteView = false ∧ t.isTypedView = false := by
  cases t <;> first | contradiction | exact ⟨rfl,rfl⟩

private theorem host_plain (value : hostValue t) : readType t = false := by cases t <;> first | contradiction | rfl

private theorem selected (scalar : t.isScalar) : readType t = false := by cases t <;> first | contradiction | rfl

private theorem object_plain (ok : ObjectShape.describes rs obj t) : readType t = false := by
  cases t <;> try rfl
  all_goals
    rw [ObjectShape.describes.eq_def] at ok
    cases obj <;> try contradiction
  all_goals
    change (_ && false) = true at ok
    simp at ok

theorem Rule.issues (rule : Rule g f op) (read : readType (g.ty i))
    (ran : runOp policy s m op = .ok out) (write : written op i) : Issues op i := by
  have shape := rule.types.1
  have bounds := rule.types.2.1
  have loan := read_loan read
  unfold written at write
  cases op <;> try contradiction
  case scalar d expr =>
    have dst : i = d := by cases expr <;> operand_facts at write <;> exact write
    subst i
    rcases scalar_type shape with normal | permitted
    · rw [selected normal] at read; contradiction
    · rw [rule.copy _ permitted] at loan; contradiction
  case' caseOf _ _ _ b => cases b
  case' openWindow w => obtain ⟨_,_,_,_,series⟩ := w; cases series
  case' host h | object h | destination h => cases h
  case' returnOctets _ _ edit | object.restore _ _ _ _ edit => cases edit
  all_goals
    operand_facts at write
    try simp [Option.mapM,StateT.run_bind,StateT.run_pure,recordArg_run] at write
  all_goals try exact write
  all_goals
    dsimp only [Shape,Destination,Typing.Object] at shape
    try subst i
  case host.field => rw [host_plain (host_field rule.fields rule.types.1)] at read; contradiction
  case host.get _ _ x => rw [host_plain (host_get (x:=x) rule.types.1)] at read; contradiction
  case object.read => rw [object_plain shape.2.2] at read; contradiction
  case lendOctets => have h := byte_of_lends shape; rw [(nonbyte read).1] at h; contradiction
  case host.shareBytes =>
    have view := (WindowHomes.sharesOctets_read shape).1
    simp [Ty.isWindow,(nonbyte read).1,(nonbyte read).2] at view
  case object.lend =>
    have view := (Ty.elementLoan_spec shape).2.1
    simp [Ty.isWindow,(nonbyte read).1,(nonbyte read).2] at view
  case object.restore.true =>
    have owned := Ty.elementLoan_owned shape.1 shape.2.symm
    rw [loan] at owned
    contradiction
  case object.view | object.project => simp [Ty.isWindow,(nonbyte read).1,(nonbyte read).2] at shape
  case openWindow.mk.none | openWindow.mk.some => simp [(nonbyte read).1] at shape
  case pack => rw [fields_own shape.2] at loan; contradiction
  case inject => rw [payload_owns shape.2] at loan; contradiction
  case divmod => rcases write with eq | eq <;> subst i <;> simp [shape.1,shape.2.1,readType] at read
  case openSpan => rw [shape.2.1] at read; contradiction
  case cellStorage dst src narrow =>
    obtain ⟨_,_,_,target⟩ := shape
    rw [target] at read
    cases narrow <;> contradiction
  case object.beginPrefix =>
    obtain ⟨_,_,dst⟩ := shape
    rw [dst] at read; contradiction
  case object.openPrefix | object.closePrefix =>
    obtain ⟨_,_,left,right⟩ := shape
    first | rw [left] at read | rw [right] at read
    contradiction
  case' object.popPrefix => obtain ⟨_,shape⟩ := pop_prefix_type (g := g) shape
  case object.popPrefix | cellTake | take | stake | compactNext | compactNextBack =>
    operand_facts at bounds
    have form := (rule.sig.declared bounds.2).1
    rw [shape] at form
    cases form
    rename_i child
    rw [child.noLoan] at loan
    contradiction
  case returnOctets.true => rw [mutable_lender rule.types.1] at read; contradiction
  case move => rw [shape.2.1] at loan; rw [loan_borrowed loan] at shape; simp at shape
  all_goals try solve
    | rw [shape] at read; contradiction
    | rw [shape.1] at read; contradiction
    | split at shape <;> first | contradiction | rename_i eq; rw [eq] at read; contradiction
    | replace shape := shape.1
      split at shape <;> first | contradiction | rename_i eq; rw [eq] at read; contradiction
    | obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp shape.2; rw [←eq] at read; contradiction

def Closes (op : Op) (i : Nat) : Prop := match op with | .endLoans xs => i ∈ xs | _ => False

def Changes (op : Op) (i : Nat) := Issues op i ∨ Captures op i ∨ Closes op i

theorem Rule.keeps (rule : Rule g f op) (read : readType (g.ty i)) (ran : runOp policy s m op = .ok out)
    (unchanged : ¬ Changes op i) : Avoids i op := by
  rintro ⟨r,j⟩ port change eq
  dsimp only at eq
  subst j
  have loan := read_loan read
  apply unchanged
  cases r <;> try contradiction
  case write => exact .inl (rule.issues read ran port)
  case take => exact .inr (.inl (captures rule.sig rule.fields loan rule.types ran (.inl port)))
  case update => exact .inr (.inl (captures rule.sig rule.fields loan rule.types ran (.inr ⟨port,change⟩)))
  case clear =>
    have access := (rule.reads.2.1 _ port).1
    rcases access with end_ | ⟨light,_⟩
    · cases op <;> try contradiction
      operand_facts at port
      exact .inr (.inr (by simpa [Closes] using port))
    · rw [rule.mandatory i (rule.types.2.1 _ port) loan] at light
      contradiction

/-- An ordinary primitive that creates, transfers and ends no live
    reference or slice preserves all descriptor paths in the frame. -/
theorem Links.stable (h : Links g f s) (rule : Rule g f op) (ran : runOp policy s m op = .ok out)
    (stable : ∀ i, readType (g.ty i) → ¬ Changes op i) : Links g (result g f op out.ok) out.slots :=
  h.unchanged (fun i read => rule.keeps read ran (stable i read)) ran

end Vive.Core.Reference.Typed.Loans
