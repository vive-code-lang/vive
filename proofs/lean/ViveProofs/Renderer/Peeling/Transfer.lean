-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Writes

/-! C parameter transfer preserves the declared type of each object.
    A pointer lends its caller cell to the matching callee parameter.
    Its type is consequently preserved when the call returns. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar
variable {site : Invocation} {formals : List Variable} {a : Actual} {formal : Variable} {parent fresh child : Store}

abbrev Kinds := Nat → Option CType
abbrev Declared (w : Worker) (s : Store) := kinds s = kinds (w.storage [])

theorem storage (w : Worker) (xs : List Int) : Declared w (w.storage xs) := by
  funext i
  simp [Worker.storage,kinds,Option.map_map,Function.comp_def]

private theorem passed (h : a.pass formal addr parent = some cell) :
    cell.ty = formal.ty ∧ (a.pointer → parent (addr a.place) = some cell) := by
  cases ptr : a.pointer <;> simp [Actual.pass,ptr,guard,Option.bind_eq_some] at h
  · obtain ⟨_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,by simp⟩
  · exact ⟨h.2.2.1,fun _ => h.2.1⟩

structure Transfer (site : Invocation) (formals : List Variable) (fresh : Store) (addr : Address)
    (parent child : Store) : Prop where
  arity : site.args.length = formals.length
  argument : ∀ i (inside : i < formals.length), ∃ cell, child i = some cell ∧
    site.args[i].pass formals[i] addr parent = some cell
  local_ : ∀ i, formals.length ≤ i → child i = fresh i

theorem transfer (h : site.enter formals fresh addr parent = some child) :
    Transfer site formals fresh addr parent child := by
  unfold Invocation.enter at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  refine ⟨ok.2.1,?_,?_⟩
  · intro i inside
    have arg : i < site.args.length := by rw [ok.2.1]; exact inside
    obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (ok.2.2 i (List.mem_range.mpr inside))
    exact ⟨v,by simp [inside,read],by simpa [Invocation.transferred,arg,inside] using read⟩
  · intro i hi
    simp [Nat.not_lt.mpr hi]

theorem initialized (h : site.enter w.params (w.storage []) addr parent = some child) : Declared w child := by
  obtain ⟨_,binding,local_⟩ := transfer h
  funext i
  unfold kinds
  by_cases param : i < w.params.length
  · obtain ⟨v,read,slot⟩ := binding i param
    have ty := (passed slot).1
    simp [Worker.storage,Worker.vars,List.getElem?_append_left param,read,ty,param]
  · rw [local_ _ (Nat.le_of_not_gt param)]

def Corresponds (site : Invocation) (addr : Address) (parent : Store) (child : Kinds) :=
  ∀ i j, site.referent addr i = some j → child j = kinds parent i

theorem restorable (h : site.enter formals fresh addr parent = some child) :
    Corresponds site addr parent (kinds child) := by
  obtain ⟨arity,binding,_⟩ := transfer h
  intro i j hit
  obtain ⟨inside,ptr,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
  have par : j < formals.length := arity ▸ inside
  obtain ⟨v,val,pass⟩ := binding j par
  obtain ⟨pointer,at_⟩ := Bool.and_eq_true_iff.mp ptr
  have loc : addr site.args[j].place = i := beq_iff_eq.mp at_
  have read := (passed pass).2 pointer
  rw [loc] at read
  simp [kinds,val,read]

theorem returned (same : Corresponds site addr parent (kinds child)) :
    kinds (site.restore addr parent child) = kinds parent := by
  funext i
  cases hit : site.referent addr i with
  | none => simp [kinds,Invocation.restore,hit]
  | some j => simpa [kinds,Invocation.restore,hit] using same i j hit

end ViveProofs.Renderer.Peeling
