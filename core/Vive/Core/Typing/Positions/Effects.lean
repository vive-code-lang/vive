-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Arguments
import Vive.Core.Typing.Delta
import Vive.Core.Typing.Outputs
import Vive.Core.Typing.PermissionFacts
import Vive.Core.Loans.Shared

/-! Only constructors, moves, extractions and ticket claims may write
    a position with a declared descriptor through a primitive instruction. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {op : Op} {i j : Nat} {t : Ty}

inductive PositionWrite : Op → Nat → Prop where
  | claim : PositionWrite (.destination (.claim dst view idx)) dst
  | pack : PositionWrite (.pack dst fields) dst
  | inject : PositionWrite (.inject dst tag fields) dst
  | move : PositionWrite (.move src dst) dst
  | unpack (field : dst ∈ ids) : PositionWrite (.unpack src ids) dst
  | branch (field : dst ∈ ids) : PositionWrite (.caseOf src tag ids false) dst

def SlotTypes (g : Env) := ∀ i, i < g.slots.size → SlotType g.records g.caller.params (g.ty i)

def needsOrigin (rs : List Record) (op : Op) (t : Ty) :=
  (t.scopedRoots? rs).isSome || t.isLoan && (loanSource op t).isNone

private theorem supplied (formed : Formed (findDecl? rs Record.name) ps false t) : needsOrigin rs op t = false := by
  have loan : t.isLoan = false := by cases formed <;> rfl
  simp [needsOrigin,formed.unscoped,loan]

private theorem slot_type (slots : SlotTypes g) (eq : g.ty j = t) (different : t ≠ (default : Slot).ty) :
    SlotType g.records g.caller.params t := by
  by_cases inside : j < g.slots.size
  · rw [←eq]; exact slots _ inside
  have : g.ty j = (default : Slot).ty := by simp [Env.ty,Env.slot,inside,Array.getElem?_eq_none (Nat.le_of_not_gt inside)]
  exact (different (eq.symm.trans this)).elim

private theorem inspect_type {ids : List Nat} (payload : g.payload (g.ty src) tag true true = some (ids.map g.ty)) (hit : i ∈ ids) :
    (g.ty i).isLoan := by
  cases t : g.ty src <;> rw [t] at payload <;> try contradiction
  rename_i elem
  cases elem <;> try contradiction
  obtain ⟨r,lookup,payload⟩ := Option.bind_eq_some.mp payload
  obtain ⟨_,_,payload⟩ := Option.bind_eq_some.mp payload
  have mem := List.mem_map_of_mem (f:=g.ty) hit
  rw [←Option.some.inj payload] at mem
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
  rw [←eq]
  rfl

/-- If a destination needs a declared origin, the operation is a
    constructor, extraction, ticket claim or move. -/
theorem named_write (slots : SlotTypes g) (nom : Nominals g) (typed : Shape g op)
    (pos : needsOrigin g.records op (g.ty i)) (copy : ∀ dst e, op = .scalar dst e → (.copy,g.ty i) ∉ usedBy g op)
    (port : (.write,i) ∈ (operands op).1) : PositionWrite op i := by
  have m := write_edit port
  cases op
  case scalar d expr =>
    simp at m
    subst i
    rcases scalar_type typed with scalar | grant
    · cases t : g.ty d <;> rw [t] at pos scalar <;> contradiction
    exact (copy _ _ rfl grant).elim
  case openScalar d fn args =>
    simp at m
    subst i
    cases fn with
    | integer fn =>
      have kind := typed.2.1
      split at kind
      · rw [kind] at pos; contradiction
      cases t : g.ty d <;> rw [t] at pos kind <;> contradiction
    | floating fn =>
      have allowed := typed.2
      simp only [FloatFn.accepts,Bool.and_eq_true] at allowed
      have kind := allowed.1.1.2
      split at kind
      · rw [eq_of_beq kind] at pos; contradiction
      cases t : g.ty d <;> rw [t] at pos kind <;> contradiction
  case' caseOf _ _ _ b => cases b
  case' bank h | host h | object h | destination h | protocol h => cases h
  case openWindow win =>
    simp at m
    subst i
    have byte := typed.2.1
    cases kind : g.ty win.dst <;> rw [kind] at pos byte <;> contradiction
  case' returnOctets _ _ edit | object.restore _ _ _ _ edit => cases edit
  all_goals delta_facts at m
  all_goals try simp [group] at m
  all_goals try subst i
  all_goals try solve | constructor | constructor; assumption
  case returnOctets.true =>
    rw [mutable_lender typed] at pos
    contradiction
  all_goals simp only [Shape,Destination,Object,Protocol,Bank] at typed
  all_goals try solve
    | rw [typed] at pos; contradiction
    | rw [typed.1] at pos; contradiction
    | rw [typed.2.1] at pos; contradiction
    | split at typed <;> first | contradiction | rename_i eq; rw [eq] at pos; contradiction
  case divmod => rcases m with eq | eq <;> subst i <;> simp [typed.1,typed.2.1,Ty.scopedRoots?,ScopedRecords.roots?,needsOrigin,Ty.isLoan] at pos
  case caseOf.true =>
    have loan := inspect_type typed.2 m
    cases eq : g.ty i <;> rw [eq] at loan pos <;> contradiction
  case host.shareBytes d h =>
    have win := (WindowHomes.sharesOctets_read (source:=g.ty h) (target:=g.ty d) typed).1
    cases t : g.ty d <;> rw [t] at pos win <;> contradiction
  case host.field d _ _ _ _ =>
    have value := host_field_form nom typed
    cases t : g.ty d <;> rw [t] at pos value <;> contradiction
  case host.get d _ x =>
    have value := host_get (x:=x) typed
    cases t : g.ty d <;> rw [t] at pos value <;> contradiction
  case cellStorage narrow =>
    obtain ⟨_,_,_,dst⟩ := typed
    rw [dst] at pos
    cases narrow <;> contradiction
  case cellTake | take | stake | compactNext | compactNextBack =>
    have ty := slot_type slots typed (by intro eq; cases eq)
    cases ty
    rename_i child
    rw [supplied child] at pos
    contradiction
  case bank.restore => rw [typed.2] at pos; contradiction
  case compactOpen | compactLast | borrowCell | openSlice | destination.finish =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp typed.2
    rw [←eq] at pos
    contradiction
  case borrow =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp typed
    rw [←eq] at pos
    contradiction
  case compactClose =>
    have buf := typed.1
    split at buf <;> first | contradiction | rename_i eq; rw [eq] at pos; contradiction
  case object.restore.true _ _ extent _ =>
    obtain ⟨root,_⟩ := Ty.elementLoan_exclusive typed.1 typed.2.symm
    rw [root] at pos
    cases extent <;> try contradiction
    obtain ⟨eq,_,whole,_⟩ := Ty.elementLoan_place typed.1
    rcases ((Ty.wholeView_iff ..).mp whole).2 with view | view
    all_goals
      rw [eq] at view
      have formed := slot_type slots view (by intro eq; cases eq)
      simp only [LoanExtent.sourceType,supplied formed] at pos
      contradiction
  case object.beginPrefix =>
    obtain ⟨_,_,dst⟩ := typed
    rw [dst] at pos; contradiction
  case object.openPrefix | object.closePrefix =>
    obtain ⟨_,_,left,right⟩ := typed
    first | rw [left] at pos | rw [right] at pos
    contradiction
  case object.popPrefix =>
    obtain ⟨_,ty⟩ := pop_prefix_type (g := g) typed
    have formed := slot_type slots ty (by intro eq; cases eq)
    cases formed
    rename_i child
    rw [supplied child] at pos
    contradiction
  case object.reborrow d _ =>
    obtain ⟨win,_⟩ | ⟨dst,_⟩ | ⟨_,dst,_⟩ := Ty.whole_types typed
    · cases t : g.ty d <;> rw [t] at pos win <;> contradiction
    all_goals rw [dst] at pos; contradiction
  case object.lend d _ _ _ =>
    have win := (Ty.elementLoan_spec typed).2.1
    cases t : g.ty d <;> rw [t] at pos win <;> contradiction
  case object.project d _ _ _ | object.view d _ _ _ _ =>
    have win := typed.1
    cases t : g.ty d <;> rw [t] at pos win <;> contradiction
  case object.read =>
    have view := typed.1
    unfold Ty.isTypedView at view
    split at view <;> try contradiction
    rename_i eq
    have child := slot_type slots eq (by intro eq; cases eq)
    have same := typed.2.1
    rw [eq] at same
    rw [←Option.some.inj same,supplied child] at pos
    contradiction
  case lendOctets =>
    rcases Ty.octet_view typed with ⟨view,_⟩ | ⟨view,_⟩ <;> rw [view] at pos <;> contradiction

theorem position_write (sig : Signature g) (nom : Nominals g) (copy : NoScopedCopies g op) (typed : Shape g op)
    (kind : (g.ty i).isLoan = false) (declared : g.roots i = some root) (port : (.write,i) ∈ (operands op).1) :
    PositionWrite op i := by
  have pos := sig.scoped (roots_bound declared) (by simp [declared]) kind
  refine named_write (fun _ hi => (sig.declared hi).1) nom typed (by simp [needsOrigin,pos]) ?_ port
  intro _ _ _ grant
  rw [copy _ grant] at pos
  contradiction

end Vive.Core.Typing
