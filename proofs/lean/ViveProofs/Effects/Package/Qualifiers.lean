-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Forms
import ViveProofs.Effects.Package.Target

/-! A qualified call uses an explicit import before interpreting
    a qualifier as the current module's own name. Logical and physical
    forwarding consequently select the same shared value. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
open Claims (Context)
open Std (HashMap)

theorem imported {v : Context} (name : v.owner.imports[q]? = some k) : v.qualifiedModule q site = v.scope.module? k := by
  simp [Vive.Surface.Package.Names.qualifiedModule,name]

theorem local_iff {v : Context} (free : v.owner.imports[q]? = none) :
    v.qualifiedModule q site = .ok m ↔ q = v.owner.name ∧ v.owner = m := by
  unfold Vive.Surface.Package.Names.qualifiedModule
  rw [free]
  by_cases own : q = v.owner.name <;> simp [own,failAt,Bind.bind,Except.bind,pure,Except.pure]

theorem resolves_iff {v : Context} (coh : Coherent v.scope) : v.qualifiedModule q site = .ok m ↔
    (∃ k, v.owner.imports[q]? = some k ∧ Locates v.scope k m) ∨
      (v.owner.imports[q]? = none ∧ q = v.owner.name ∧ v.owner = m) := by
  cases lookup : v.owner.imports[q]? with
  | none => simp [local_iff lookup]
  | some k => simp [imported lookup,module_iff coh]

theorem member_key {v : Context} (parts : qualified t.text = some (q,n))
    (slot : v.qualifiedModule q t.toSite = .ok m) (value : n ∈ m.members)
    (free : t.text ∉ v.privateNames) (ok : v.resolve t = .ok name) :
    name = {t with text := memberName m.package m.name n} := by
  have miss := HashMap.getElem?_eq_none free
  have selected := HashMap.mem_iff_contains.mp value
  unfold Vive.Surface.Package.Names.resolve at ok
  by_cases guard_ : t.text.startsWith "mixed_" && v.local t.text == t.text
  · rw [if_pos guard_] at ok
    obtain ⟨_,impossible,_⟩ := Vive.Core.Result.bind_ok ok
    cases impossible
  simp only [if_neg guard_,pure_bind,miss,parts] at ok
  obtain ⟨_,load,ok⟩ := Vive.Core.Result.bind_ok ok
  cases Except.ok.inj (slot.symm.trans load)
  obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok
  simp [selected] at ok
  exact (Except.ok.inj ok).symm

def Unbound (v : Context) (d : Decl) := ∀ k, Physical.Target d k → k ∉ v.privateNames

theorem target (logical : Destination v.scope v.owner d r) (coh : Coherent v.scope) (member : r.callee ∈ r.owner.members)
    (free : Unbound v d) (physical : linkDeclaration v d = .ok out) :
    Physical.Target out (memberName r.owner.package r.owner.name r.callee) := by
  obtain ⟨f,t,q,k,found,call,spell,alias_,owner,_⟩ := logical
  obtain ⟨label,read,used⟩ := Claims.target_name physical found call
  have slot : v.qualifiedModule q t.toSite = .ok r.owner := by rw [imported alias_]; exact (module_iff coh).mpr owner
  have key_ := member_key spell slot member (free t.text ⟨f,t,_,found,call,rfl⟩) read
  simpa [key_] using used

end ViveProofs.Effects.Package.Qualifiers
