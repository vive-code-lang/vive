-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Names
import ViveProofs.Packages.Resolution.Local

/-! Exclusive-slice lowering can replace an authored declaration by a
    worker. Rebasing the method table changes precisely the identities
    of the method and the target, retaining all dispatch keys. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core ExclusiveSlices

def Binding.rename (f : String → String) : Binding → Binding
  | .tuple ts t => .tuple ts (f t)
  | .receiver ty t => .receiver ty (f t)
  | .family n i => .family n {i with target := f i.target}

private def row (f : String → String) (b : ProcedureBindings) := {b with
  targets := b.targets.map fun (ts,t) => (ts,f t)
  receivers := b.receivers.map fun (t,n) => (t,f n)
  families := b.families.map fun (v : String × InterfaceImpl) => (v.1,{v.2 with target := f v.2.target})}

private theorem forward (f : String → String) (b : ProcedureBindings) (m : Offered b item) :
    Offered (row f b) (item.rename f) := by
  cases item <;> exact List.mem_map.mpr ⟨_,m,rfl⟩

private theorem backward (f : String → String) (b : ProcedureBindings) (h : Offered (row f b) item) :
    ∃ before, Offered b before ∧ before.rename f = item := by
  cases item with
  | tuple ts t =>
    obtain ⟨⟨ks,v⟩,m,e⟩ := List.mem_map.mp h
    cases e; exact ⟨.tuple _ v,m,rfl⟩
  | receiver ty t =>
    obtain ⟨⟨k,v⟩,m,e⟩ := List.mem_map.mp h
    cases e; exact ⟨.receiver _ v,m,rfl⟩
  | family n impl =>
    obtain ⟨⟨k,v⟩,m,e⟩ := List.mem_map.mp h
    cases e; exact ⟨.family _ v,m,rfl⟩

def Rebased (f : String → String) (source result : MethodTable) :=
  ∀ key offer, Published result key offer ↔
    ∃ original before, Published source original before ∧ f original = key ∧ before.rename f = offer

theorem Rebased.id (table : MethodTable) : Rebased _root_.id table table := by
  have same (i : Binding) : i.rename _root_.id = i := by cases i <;> rfl
  simp [Rebased,same]

private theorem translated (f : String → String) (src : MethodTable) :
    Rebased f src (src.map fun (n,b) => (f n,row f b)) := by
  intro k item
  constructor
  · rintro ⟨s,entry,offer⟩
    obtain ⟨⟨n,b⟩,m,e⟩ := List.mem_map.mp entry
    cases e
    obtain ⟨before,yes,eq⟩ := backward f b offer
    exact ⟨n,before,⟨b,m,yes⟩,rfl,eq⟩
  · rintro ⟨n,prev,⟨b,m,hit⟩,rfl,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,forward f b hit⟩

private theorem map_result {xs : List α} {act : α → Result β} {f : α → β}
    (ok : xs.mapM act = .ok ys) (each : ∀ x y, act x = .ok y → y = f x) : ys = xs.map f := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,hit,more⟩ := Result.bind_ok ok
    obtain ⟨_,rest,done⟩ := Result.bind_ok more
    cases done
    rw [each _ _ hit,ih rest,List.map_cons]

private def linkName (a : Authored) (s : ProcedureScope) (name : String) : Result String :=
  match a.target? s name with
  | some id => pure id
  | none => if s.procs.any (·.name == name) then pure name else throw s!"missing authored method target '{name}'"

private theorem named (hit : linkName a s n = .ok new) : new = a.rename s n := by
  unfold linkName at hit
  unfold Authored.rename
  cases seen : a.target? s n <;> simp only [seen] at hit
  · split at hit <;> cases hit; rfl
  · cases hit; rfl

theorem rename_methods (hit : Authored.linkMethods a s before = .ok after) : Rebased (a.rename s) before after := by
  let f := a.rename s
  have outputs : after = before.map (fun (n,b) => (f n,row f b)) := by
    refine map_result hit ?_
    rintro ⟨n,b⟩ x ok
    obtain ⟨ts,exact_,ok⟩ := Result.bind_ok ok
    obtain ⟨rs,receivers,ok⟩ := Result.bind_ok ok
    obtain ⟨fs,families,ok⟩ := Result.bind_ok ok
    obtain ⟨key,method,ok⟩ := Result.bind_ok ok
    cases ok
    rw [named method]
    have et : ts = (row f b).targets := by
      refine map_result exact_ ?_
      rintro ⟨ts,t⟩ _ h
      obtain ⟨_,read,same⟩ := Result.bind_ok h
      cases same; rw [named read]
    have er : rs = (row f b).receivers := by
      refine map_result receivers ?_
      rintro ⟨k,t⟩ _ h
      obtain ⟨_,read,same⟩ := Result.bind_ok h
      cases same; rw [named read]
    have ef : fs = (row f b).families := by
      refine map_result families ?_
      rintro ⟨k,impl⟩ _ h
      obtain ⟨_,read,same⟩ := Result.bind_ok h
      cases same; rw [named read]
    rw [et,er,ef]
    rfl
  rw [outputs]
  exact translated f before

end ViveProofs.Packages.Resolution
