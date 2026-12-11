-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Access
import Vive.Core.Typing.Anchors
import Vive.Core.Typing.Positions.Effects
import Vive.Core.Check.Names
import Vive.Core.Loans.Shared

/-! Exclusive view writes require immediate source availability.
    Storable values and the members of an opened product or variant
    cannot introduce an exclusive view. -/
namespace Vive.Core.Check.Flow.AccessFacts
open Typing
variable {g : Env}

private theorem ordinary (h : Formed readRecord ps allow t) : t.isExclusiveView = false := by cases h <;> rfl

private theorem memberType {r : Record} {f : Field} (type_ : FieldType rs r f)
    (args : BindsTypes (findDecl? rs Record.name) r.params ps b) : (f.ty.subst b).isExclusiveView = false := by
  simp only [FieldType] at type_
  split at type_
  · have allowed := type_.1
    cases eq : f.ty <;> rw [eq] at allowed <;> first | contradiction | simp [Ty.subst,Ty.isExclusiveView]
  split at type_
  all_goals try (rename_i eq; rw [eq]; simp [Ty.subst,Ty.isExclusiveView]; done)
  simp only [Bool.and_false,Bool.false_eq_true,↓reduceIte] at type_
  exact (type_.1.substitute args).elim ordinary ordinary

private theorem product (nominals : ∀ r ∈ rs, Nominal rs r) (slot : SlotType rs ps (.named n ts))
    (pick : findDecl? rs Record.name n = some r) (member : f ∈ r.fieldsAt ts) : f.ty.isExclusiveView = false := by
  change Formed _ _ true (.named n ts) at slot
  cases slot with
  | named present count _ _ _ types =>
    cases Option.some.inj (pick.symm.trans present)
    obtain ⟨field,mem,rfl⟩ := List.mem_map.mp member
    exact memberType ((nominals _ (findDecl?_member pick).1).2.2.2 _ mem) (.zip count types)

private theorem fields (nominals : ∀ r ∈ g.records, Nominal g.records r) (slot : SlotType g.records ps t)
    (pick : g.fields t = some members) (mem : u ∈ members) : u.isExclusiveView = false := by
  cases t <;> try contradiction
  case array n elem =>
    cases Option.some.inj pick
    have eq := (List.mem_replicate.mp mem).2
    subst u
    cases slot
    exact ordinary (by assumption)
  case named =>
    obtain ⟨r,seen,pick⟩ := Option.bind_eq_some.mp pick
    obtain ⟨_,_,pick⟩ := Option.bind_eq_some.mp pick
    cases Option.some.inj pick
    obtain ⟨f,member,rfl⟩ := List.mem_map.mp mem
    exact product nominals slot seen member

private theorem payload (declarations : borrowed = false → (∀ r ∈ g.records, Nominal g.records r) ∧ SlotType g.records ps t)
    (pick : g.payload t tag true borrowed = some members) (mem : u ∈ members) : u.isExclusiveView = false := by
  unfold Env.payload at pick
  obtain ⟨_,mode,pick⟩ := Option.bind_eq_some.mp pick
  split at pick <;> try contradiction
  rename_i name args eq
  obtain ⟨r,seen,pick⟩ := Option.bind_eq_some.mp pick
  obtain ⟨_,_,pick⟩ := Option.bind_eq_some.mp pick
  cases Option.some.inj pick
  obtain ⟨⟨f,_⟩,member,rfl⟩ := List.mem_map.mp mem
  cases borrowed <;> try rfl
  obtain ⟨nominals,slot⟩ := declarations rfl
  have ty : t = .named name args := by
    cases t <;> first | contradiction | exact eq
  rw [ty] at slot
  have found : f ∈ r.fieldsAt args := by
    have hit := List.fst_mem_of_mem_zipIdx member
    exact List.mem_of_mem_drop (List.mem_of_mem_take hit)
  exact product nominals slot seen found

private theorem slot_type (sig : Signature g) (i : Nat) : SlotType g.records g.caller.params (g.ty i) := by
  by_cases hi : i < g.slots.size
  · exact (sig.declared hi).1
  simp only [Env.ty,Env.slot,getElem?_neg g.slots i hi,Option.getD_none]
  first | exact Formed.integer | exact Formed.word | exact Formed.boolean

private theorem one {i j : Nat} (pick : (i,SlotState.live) ∈ [(j,SlotState.live)]) : i = j :=
  (Prod.mk.inj (List.mem_singleton.mp pick)).1

private theorem selected {i root : Nat} {xs : List Nat} {loan : Bool}
    (pick : (i,SlotState.live) ∈ group xs (fun _ => .live) ++ if loan then [] else [(root,.vacant)]) : i ∈ xs := by
  cases loan <;> simpa [group] using pick

private theorem octets {ty : Ty} (lends : ty.lendsOctets t) (edit : t.isExclusiveView) : t = Ty.mutbytes := by
  unfold Ty.lendsOctets at lends
  split at lends <;> first | contradiction | rfl

private theorem window {t : Ty} (bytes : t.isByteView) (edit : t.isExclusiveView) : t.byteCarrier = Ty.mutbytes := by
  cases t <;> first | contradiction | rfl | skip
  case packedBytes w f => cases w <;> first | contradiction | rfl

set_option maxHeartbeats 0 in
theorem guarded_of_opening (types : Shape g op) (schema : (op matches .unpack .. | .caseOf ..) →
    (∀ i, g.roots i = none) ∨ Signature g ∧ ∀ r ∈ g.records, Nominal g.records r) :
    Guarded g op := by
  rintro ⟨role,i⟩ mem write edit src from_
  cases role <;> try contradiction
  have dest := write_edit mem
  have origin := Option.mem_toList.mp from_
  change (g.ty i).isExclusiveView = true at edit
  clear mem write from_
  cases op
  case' bank a | host a | protocol a | destination a | object a => cases a
  case' openWindow w => cases w
  case' borrow _ _ path => obtain ⟨flag,_⟩ := path; cases flag
  case unpack a ids =>
    rcases schema rfl with none_ | ⟨sig,nominals⟩
    · simp [writeRoots,none_] at origin
    rw [changes_unpack] at dest
    have member : i ∈ ids := selected (loan:=false) (root:=a) dest
    have plain := fields nominals (slot_type sig a) types.2 (List.mem_map_of_mem (f:=g.ty) member)
    rw [plain] at edit
    contradiction
  case caseOf a tag ids loan =>
    rw [changes_caseOf] at dest
    have member : i ∈ ids := selected dest
    have declared (own : loan = false) : (∀ r ∈ g.records, Nominal g.records r) ∧ SlotType g.records g.caller.params (g.ty a) := by
      rcases schema rfl with none_ | ⟨sig,nominals⟩
      · simp [writeRoots,none_,own] at origin
      exact ⟨nominals,slot_type sig a⟩
    have plain := payload declared types.2 (List.mem_map_of_mem (f:=g.ty) member)
    rw [plain] at edit
    contradiction
  all_goals try contradiction
  all_goals simp only [writeRoots,loanSource] at origin
  all_goals try contradiction
  case' openWindow => rw [changes_window] at dest
  case' host.table => rw [Typing.changes_table] at dest
  all_goals have eq := one dest
  all_goals subst i
  case host.shareBytes d h =>
    have read := (WindowHomes.sharesOctets_read (source:=g.ty h) (target:=g.ty d) types).2
    simp [edit] at read
  case host.table => rw [types.1] at edit; contradiction
  case host.get => split at origin <;> first | contradiction | rename_i typ; rw [eq_of_beq typ] at edit; contradiction
  all_goals have eq := Option.some.inj origin
  all_goals subst src
  case object.lend | object.view | object.project => simp [guard,edit]; rfl
  case lendOctets => simp [guard,octets types edit,Ty.byteCarrier]; rfl
  case openWindow => simp [guard,window types.2.1 edit]; rfl
  case destination.claim =>
    have slot := types.1
    split at slot <;> try contradiction
    rename_i _ eq
    rw [eq] at edit
    contradiction
  case openSpan => rw [types.2.1] at edit; contradiction
  all_goals
    obtain ⟨_,_,eq⟩ := Option.map_eq_some'.mp (by first | exact types.2 | exact types)
    rw [←eq] at edit
    contradiction

theorem guarded (sig : Signature g) (nominals : ∀ r ∈ g.records, Nominal g.records r) (types : Shape g op) :
    Guarded g op :=
  guarded_of_opening types (fun _ => .inr ⟨sig,nominals⟩)

end Vive.Core.Check.Flow.AccessFacts
