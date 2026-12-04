-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Fields
import ViveProofs.CoreSyntax.Physical.Nominal.Sections

/-! A vtable declares its member names and the type and mode
    of each callback slot in source order. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Slot Ty MethodMode MethodSlots TypeScope Record)
open Vive.Frontend (RecordSource)
open Vive.Frontend.RecordSource (vtableMember)
open Header (bind_iff)
open Types (Each)

def MethodSlot (scope : TypeScope) (loc : String) (field : Bool × String) (out : Ty × MethodMode) :=
  ∃ s, Resolved.TypedSlot scope [] loc field.2 s ∧ (field.1 → s.live) ∧
    out = (s.ty,if field.1 then .edit else s.methodMode)

private theorem methodSlot_iff (scope : TypeScope) :
    RecordSource.methodSlot scope.resolve loc field = .ok out ↔ MethodSlot scope loc field out := by
  unfold RecordSource.methodSlot MethodSlot
  rw [bind_iff]
  apply exists_congr
  intro s
  rw [Resolved.slot_iff]
  cases field.1 <;> cases s.live <;> simp [eq_comm,bind,Except.bind,pure,Except.pure,throw]

def Callback (scope : TypeScope) (loc : String) (words : List String) (out : String × MethodSlots) :=
  ∃ n args slots, words = n :: args ∧ Header.Name n ∧ Each (MethodSlot scope loc) (RecordSource.methodFields args) slots ∧
    out = (n,slots)

theorem callback_iff (scope : TypeScope) : vtableMember scope.resolve loc words = .ok out ↔ Callback scope loc words out := by
  cases words with
  | nil => simp [vtableMember,Callback,throw]
  | cons n ws =>
    simp only [vtableMember,bind_iff,Types.each_iff,methodSlot_iff,Header.identifier_iff,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨ss,slots,_,⟨id,rfl⟩,rfl⟩
      exact ⟨_,ws,ss,rfl,id,slots,rfl⟩
    · rintro ⟨_,_,ss,e,id,slots,rfl⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨ss,slots,n,⟨id,rfl⟩,rfl⟩

def Borrowed (r : RecordSource) :=
  r.params = [] ∧ r.isResource = false ∧ r.isVariant = false ∧ r.isHostView = false ∧ r.mobile = false

def Interface (scope : TypeScope) (r : RecordSource) (ws : List String) (out : Record) :=
  ∃ parts callbacks, Borrowed r ∧ Sections ws parts ∧ Each (Callback scope r.location) parts callbacks ∧
    out = {name := r.name,origin := r.origin,isPrivate := r.isPrivate,fields := [],vtable := callbacks}

private theorem borrowed (r : RecordSource) :
    (r.params.isEmpty && !r.isResource && !r.isVariant && !r.isHostView && !r.mobile) ↔ Borrowed r := by
  simp [Borrowed,and_assoc]

theorem interface_iff (scope : TypeScope) : RecordSource.vtable scope.resolve raw ws = .ok r ↔ Interface scope raw ws r := by
  unfold RecordSource.vtable
  by_cases ok : Borrowed raw
  · rw [if_pos ((borrowed _).mpr ok)]
    simp only [pure_bind,bind_iff,Types.each_iff,callback_iff]
    simp only [pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨callbacks,read,rfl⟩
      exact ⟨_,callbacks,ok,Sections.all ws,read,rfl⟩
    · rintro ⟨parts,callbacks,_,h,read,rfl⟩
      rw [h.parse]
      exact ⟨callbacks,read,rfl⟩
  · rw [if_neg (fun h => ok ((borrowed _).mp h))]
    exact ⟨fun h => by contradiction,fun ⟨_,_,h,_⟩ => (ok h).elim⟩

end ViveProofs.CoreSyntax.Physical.Nominal
