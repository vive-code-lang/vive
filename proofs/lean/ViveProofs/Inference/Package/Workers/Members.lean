-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Materialize
import ViveProofs.Effects.Package.Names
import Vive.Core.Result

/-! Shared physical layouts use canonical member keys. Their
    hexadecimal components exclude the reserved character that
    marks every logical instance, so they cannot replace its layout. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Scope Interface Member ABI PhysicalMembers memberName memberABI)
open Vive.Core.Result (bind_ok)

structure Defined (m : Interface) (f : Member) (a : ABI) : Prop where
  name : a.layout.name = memberName m.package m.name f.name.text
  exported : a.layout.isPrivate = false
  checked : a.layout.checkedInputs = true
  contract : a.contract.name = a.layout.name
  spawn : a.contract.spawn = f.effects.any (·.text == "spawn")
  split : a.contract.split = !f.exits.isEmpty

theorem member_defined (h : memberABI env m f = .ok a) : Defined m f a := by
  unfold memberABI at h
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,h⟩ := bind_ok h
  dsimp only at h
  split at h
  · split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨_,_,h⟩ := bind_ok h
    cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · split at h
    · obtain ⟨_,_,h⟩ := bind_ok h
      cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · split at h <;> try contradiction
      simp only [pure_bind] at h
      obtain ⟨_,_,h⟩ := bind_ok h
      cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Reserved (k : String) := '$' ∈ k.toList

theorem apart {k : String} (h : Reserved k) (pkg mod name : String) : memberName pkg mod name ≠ k := by
  have no (s : String) : '$' ∉ Effects.Package.component s := fun mem =>
    (by decide : '$' ∉ "0123456789abcdef".toList) (Effects.Package.encoded_digit mem)
  rintro rfl
  rw [Reserved,Effects.Package.member_parts] at h
  simp [no] at h

def Registered (scope : Scope) (m : Interface) := ∃ key : String, scope.modules[key]? = some m

def Allocated (scope : Scope) (env : TypeEnv) (key : String) (abi : ABI) :=
  ∃ m, Registered scope m ∧ ∃ name ∈ m.order, memberABI env m m.members[name]! = .ok abi ∧ abi.layout.name = key

def Frames (scope : Scope) (env : TypeEnv) (m : PhysicalMembers) :=
  ∀ key abi, m.layouts[key]? = some abi → Allocated scope env key abi

private theorem step (here : Registered scope m) (seen : n ∈ m.order)
    (h : PhysicalMembers.add env m current n = .ok out) (prev : Frames scope env current) : Frames scope env out := by
  unfold PhysicalMembers.add at h
  obtain ⟨abi,created,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  intro key a found
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · rename_i eq
    cases Option.some.inj found
    exact ⟨m,here,n,seen,created,eq_of_beq eq⟩
  · exact prev _ _ found

private theorem order {ns : List String} (here : Registered scope m) (all : ∀ n ∈ ns, n ∈ m.order)
    (h : ns.foldlM (PhysicalMembers.add env m) current = .ok out) (prev : Frames scope env current) : Frames scope env out := by
  induction ns generalizing current with
  | nil => cases h; exact prev
  | cons n ns ih =>
    obtain ⟨_,one,more⟩ := bind_ok h
    exact ih (fun _ mem => all _ (.tail _ mem)) more (step here (all _ (.head _)) one prev)

private def collect (env : TypeEnv) (s : PhysicalMembers) (pair : String × Interface) :=
  pair.2.order.foldlM (PhysicalMembers.add env pair.2) s

private theorem modules {ms : List (String × Interface)} (all : ∀ x ∈ ms, Registered scope x.2)
    (h : ms.foldlM (collect env) current = .ok out) (prev : Frames scope env current) : Frames scope env out := by
  induction ms generalizing current with
  | nil => cases h; exact prev
  | cons m ms ih =>
    obtain ⟨_,unit,more⟩ := bind_ok h
    rw [collect,←Array.foldlM_toList] at unit
    exact ih (fun _ mem => all _ (.tail _ mem)) more (order (all _ (.head _)) (by simp) unit prev)

theorem members (h : PhysicalMembers.load env scope = .ok out) : Frames scope env out := by
  rw [PhysicalMembers.load,Std.HashMap.foldM_eq_foldlM_toList] at h
  apply modules _ h (by simp [Frames])
  intro pair mem
  exact ⟨pair.1,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem⟩

def Clear (names : Std.HashMap String α) := ∀ k, Reserved k → names.contains k = false

theorem Frames.clear (h : Frames scope env out) : Clear out.layouts := by
  intro k used
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases hit : out.layouts[k]? with
  | none => rfl
  | some abi =>
    obtain ⟨m,_,n,_,made,eq⟩ := h k abi hit
    exact (apart used _ _ _ ((member_defined made).name.symm.trans eq)).elim

end ViveProofs.Inference.Package.Workers
