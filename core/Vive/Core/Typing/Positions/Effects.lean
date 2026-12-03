-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Arguments
import Vive.Core.Typing.Delta
import Vive.Core.Typing.Outputs
import Vive.Core.Typing.PermissionFacts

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

theorem write_edit (h : (.write,i) ∈ (operands op).1) : (i,.live) ∈ changes op (fun _ => .live) .vacant := by
  rw [changes_roles]
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem take_edit (h : (.take,i) ∈ (operands op).1) : (i,.maybeScalar) ∈ changes op (fun _ => .live) .maybeScalar := by
  rw [changes_roles]
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

private theorem slot_type (sig : Signature g) (eq : g.ty j = t) (different : t ≠ (default : Slot).ty) :
    SlotType g.records g.caller.params t := by
  by_cases inside : j < g.slots.size
  · rw [←eq]; exact (sig.declared inside).1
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

theorem position_write (sig : Signature g) (nom : Nominals g) (copy : NoScopedCopies g op) (typed : Shape g op)
    (kind : (g.ty i).isLoan = false) (declared : g.roots i = some root) (port : (.write,i) ∈ (operands op).1) :
    PositionWrite op i := by
  have pos := sig.scoped (roots_bound declared) (by simp [declared]) kind
  have m := write_edit port
  cases op
  case scalar d expr =>
    simp at m
    subst i
    rcases scalar_type typed with scalar | grant
    · cases t : g.ty d <;> rw [t] at pos scalar <;> contradiction
    rw [copy _ grant] at pos
    contradiction
  case' caseOf _ _ _ b => cases b
  case' bank h | host h | object h | destination h | protocol h => cases h
  case openWindow win =>
    simp at m
    subst i
    have byte := typed.2.1
    cases kind : g.ty win.dst <;> rw [kind] at pos byte <;> contradiction
  case' returnOctets _ _ edit => cases edit
  all_goals delta_facts at m
  all_goals try simp [group] at m
  all_goals try subst i
  all_goals try solve | constructor | constructor; assumption
  all_goals simp only [Shape,Destination,Object,Protocol,Bank] at typed
  all_goals try solve
    | rw [typed] at pos; contradiction
    | rw [typed.1] at pos; contradiction
    | rw [typed.2.1] at pos; contradiction
    | split at typed <;> first | contradiction | rename_i eq; rw [eq] at pos; contradiction
  case divmod => rcases m with eq | eq <;> subst i <;> simp [typed.1,typed.2.1,Ty.scopedRoots?] at pos
  case caseOf.true => rw [inspect_type typed.2 m] at kind; contradiction
  case host.field d _ _ _ _ =>
    have value := host_field nom typed
    cases t : g.ty d <;> rw [t] at pos value <;> contradiction
  case host.get d _ x =>
    have value := host_get (x:=x) typed
    cases t : g.ty d <;> rw [t] at pos value <;> contradiction
  case cellTake | take | stake | compactNext | compactNextBack =>
    have ty := slot_type sig typed (by intro eq; cases eq)
    cases ty
    rename_i child
    rw [child.unscoped] at pos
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
  case object.project =>
    have loan (t : Ty) (window : t.isWindow) : t.isLoan := by
      cases t <;> simp_all [Ty.isWindow,Ty.isTypedView,Ty.isByteView,Ty.isLoan]
    cases kind.symm.trans (loan _ typed.1)
  case object.view =>
    have view := typed.1
    unfold Ty.isTypedView at view
    split at view <;> first | contradiction | rename_i eq; rw [eq] at pos; contradiction
  case object.read =>
    have view := typed.1
    unfold Ty.isTypedView at view
    split at view <;> try contradiction
    rename_i eq
    have child := slot_type sig eq (by intro eq; cases eq)
    have same := typed.2.1
    rw [eq] at same
    rw [←Option.some.inj same,child.unscoped] at pos
    contradiction
  case lendOctets | returnOctets.true =>
    first | replace typed := typed.1 | skip
    unfold Ty.lendsOctets at typed
    split at typed <;> try contradiction
    all_goals rename_i a b; first | rw [a] at pos; contradiction | rw [b] at pos; contradiction

end Vive.Core.Typing
