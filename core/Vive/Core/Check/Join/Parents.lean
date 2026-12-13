-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Inputs
import Vive.Core.Check.OperandTypes.Deferred
import Vive.Core.Typing.Traversal
import Vive.Core.Loans.Shared

/-! For a well-formed borrowed destination, each immediate parent
    is an operand in the instruction. Qualified values retain their
    validated declarations when published. -/
namespace Vive.Core.Check.Join
open Typing Traversal

variable {g : Env} {i : Nat} {s t : Ty} {a : Option Ty} {ids : List Nat}

def Held (g : Env) (i : Nat) := (g.ty i).isLoan ∨ (g.roots i).isSome

theorem Source.keeps (src : Source g) (hi : i < g.slots.size) (held : Held g i) : ¬(g.slot i).canForget := by
  intro can
  rcases held with loan | named
  · rw [(plain (src.forget hi can)).1] at loan
    contradiction
  rw [src.bare hi can] at named
  contradiction

theorem window_loan (window : t.isWindow) : Ty.isLoan t := by
  cases t <;> first | contradiction | rfl

private theorem byte_loan (byte : t.isByteView) : Ty.isLoan t := by
  cases t <;> first | contradiction | rfl

private theorem octets (ok : s.lendsOctets t) : Ty.isLoan t := by
  rcases Ty.octet_view ok with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

private theorem ref_loan (eq : a.map Ty.ref = some t) : Ty.isLoan t := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp eq
  rfl

private theorem slice_loan (eq : a.map Ty.slice = some t) : Ty.isLoan t := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp eq
  rfl

private theorem ticket (t : Ticket g i v) : (g.roots i).isSome := by
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some.mp t.2.1
  simp [Env.roots,origins,hit]

private theorem payload (read : g.payload t tag true true = some (ids.map g.ty)) (mem : i ∈ ids) : (g.ty i).isLoan := by
  have hit := List.mem_map_of_mem (f:=g.ty) mem
  unfold Env.payload at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  rw [←Option.some.inj read] at hit
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hit
  rw [←eq]
  rfl

def Parent (g : Env) (i : Nat) (r : Roots) := States.Bounded g.slots.size (.loan r) ∧ Held g i

private theorem one (bound : j < g.slots.size) (held : Held g i) : Parent g i (.exact j f) :=
  ⟨fun _ mem => List.mem_singleton.mp mem ▸ bound,held⟩

private theorem immediate (types : HasOperands g op) (write : (.write,i) ∈ (operands op).1)
    (loan : loanSource op (g.ty i) = some r) : Parent g i r := by
  obtain ⟨shape,all_,regs⟩ := types
  clear regs
  cases op
  case' destination sub | object sub | host sub => cases sub
  case' caseOf _ _ _ borrow => cases borrow
  case' openWindow w => obtain ⟨dst,src,at_,len,series⟩ := w; cases series
  all_goals try exact Option.noConfusion loan
  all_goals dsimp only [loanSource] at loan
  case' host.get => split at loan <;> try contradiction
  all_goals have origin := Option.some.inj loan; subst r
  all_goals simp [operands_eq,Operation.traverse,Option.mapM,StateT.run_bind,StateT.run_pure,recordSlot_run,recordArg_run,slots_run] at write all_
  all_goals try subst i
  case host.shareBytes d h =>
    exact one all_.1 (.inl (window_loan (WindowHomes.sharesOctets_read (source:=g.ty h) (target:=g.ty d) shape).1))
  case host.table dst home rows =>
    refine ⟨?_, .inl (by rw [shape.1]; rfl)⟩
    have parents : (LoanOrigin.choices home rows (none : Option LoanField)).roots = home :: rows := by cases rows <;> rfl
    intro j mem
    change j ∈ (LoanOrigin.choices home rows (none : Option LoanField)).roots at mem
    rw [parents] at mem
    apply all_ .address
    rcases List.mem_cons.mp mem with rfl | hit <;> simp [*]
  case caseOf.true => exact one (all_ .address _ (by simp)) (.inl (payload shape.2 write))
  case destination.claim => exact one all_.1 (.inr (ticket shape))
  all_goals refine one all_.1 (.inl ?_)
  case object.reborrow =>
    obtain ⟨dst,_⟩ | ⟨dst,_⟩ | ⟨_,dst,_⟩ := Ty.whole_types shape
    · exact window_loan dst
    all_goals rw [dst]; rfl
  case object.lend => exact window_loan (Ty.elementLoan_spec shape).2.1
  case object.view | object.project => exact window_loan shape.1
  case openWindow.mk.none | openWindow.mk.some => exact byte_loan shape.2.1
  case host.get => rename_i bytes; rw [beq_iff_eq.mp bytes]; rfl
  case openSpan => rw [shape.2.1]; rfl
  case lendOctets => exact octets shape
  case openSlice => exact slice_loan shape.2
  case borrow => exact ref_loan shape
  case borrowCell | compactLast => exact ref_loan shape.2

theorem Source.parent (src : Source g) (known : OperandScope.Resolved g op) (write : (.write,i) ∈ (operands op).1)
    (hit : writeRoots g op i = some r) : Parent g i r := by
  rcases known with types | pending
  · cases op
    case' caseOf _ _ _ borrow => cases borrow
    case unpack | caseOf.false =>
      dsimp only [writeRoots] at hit
      split at hit <;> first | contradiction | exact ⟨(src.declared hit).bound,.inl (by assumption)⟩
    all_goals exact immediate types write hit
  cases op <;> first | exact False.elim pending | cases hit

private theorem from_loan (src : Source g) (hi : i < g.slots.size) (type_ : (g.ty i).isLoan)
    (bound : States.Bounded g.slots.size (.loan r)) : Legal g i (.loan r) :=
  ⟨bound,fun can => (src.keeps hi (.inl type_) can).elim,fun _ _ _ => type_⟩

theorem Source.publish (src : Source g) (hi : i < g.slots.size) (parent : Parent g i r) : Legal g i (issued g i r) := by
  rcases parent.2 with kind | named
  · exact src.issue (from_loan src hi kind parent.1)
  obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp named
  unfold issued
  rw [hit]
  split
  · exact from_loan src hi (window_loan (by assumption)) parent.1
  exact src.declared hit

theorem Source.child (src : Source g) (hi : i < g.slots.size) (parent : Parent g i (.exact j none)) :
    Legal g i (.child j first) :=
  ⟨parent.1,fun can => (src.keeps hi parent.2 can).elim,by intros; contradiction⟩

end Vive.Core.Check.Join
