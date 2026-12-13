-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Fields

/-! Comparison of two public offers as emitted by the package query.
    Numeric schemes and physical members have distinct obligations. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Vive.Surface.Package (SourceScheme)
open Wire.Object (rows)

variable {m n : Member} {x y : Option Json} {a b : SourceScheme}

def Covers (before after : Wire.Object.Fields) :=
  ∀ row ∈ before, ∃ current, (row.1,current) ∈ after ∧ Preserves row.1 row.2 current

theorem field_comparison {xs ys : Wire.Object.Fields} (left : (xs.map Prod.fst).Nodup) (right : (ys.map Prod.fst).Nodup) :
    Entry (Json.mkObj xs) (Json.mkObj ys) ↔ Covers xs ys := by
  simp only [Entry,Has,fields (Wire.Object.valid xs),true_and,Wire.Object.pairs left,Wire.Object.field right]
  exact ⟨fun h ⟨k,v⟩ => h k v,fun h k v => h (k,v)⟩

def frameOf (m : Member) (x : Option Json) := Promises.frame (clientSignature m.signature) x

def demands (m : Member) := Promises.unique (Promises.needs m)

def Bounded (old new : Option Json) := ∀ bound, old = some bound → ∃ v, new = some v ∧ Subset v bound

structure Replaces (prior : Member) (old : Option Json) (current : Member) (new : Option Json) : Prop where
  frame : Frame.Agree (frameOf current new) (frameOf prior old)
  requirements : Relaxes (demands prior) (demands current)
  guarantees : Promises.guarantees prior ⊆ Promises.guarantees current
  readOnly : prior.abi.readOnly ⊆ current.abi.readOnly
  banks : current.abi.byteBankWrites ⊆ prior.abi.byteBankWrites
  trust : current.abi.grants ⊆ prior.abi.grants
  effects : Bounded (Promises.effects prior) (Promises.effects current)

private theorem promises : Replaces m x n y ↔ Frame.Agree (frameOf n y) (frameOf m x) ∧ Relaxes (demands m) (demands n) ∧
    Promises.guarantees m ⊆ Promises.guarantees n ∧ m.abi.readOnly ⊆ n.abi.readOnly ∧ n.abi.byteBankWrites ⊆ m.abi.byteBankWrites ∧
    n.abi.grants ⊆ m.abi.grants ∧ Bounded (Promises.effects m) (Promises.effects n) :=
  ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

private theorem extra (k : String) (v : Json) :
    (k,v) ∈ description n y ↔ (k,v) ∈ fixed n y ∨ (k = "effects" ∧ Promises.effects n = some v) := by
  cases eq : Promises.effects n <;> simp [description,eq,eq_comm]

private theorem requirements :
    Covers (fixed m x) (description n y) ↔ Frame.Agree (frameOf n y) (frameOf m x) ∧ Relaxes (demands m) (demands n) ∧
      Promises.guarantees m ⊆ Promises.guarantees n ∧ m.abi.readOnly ⊆ n.abi.readOnly ∧
      n.abi.byteBankWrites ⊆ m.abi.byteBankWrites ∧ n.abi.grants ⊆ m.abi.grants := by
  simp only [Covers,extra,fixed,List.forall_mem_cons]
  simp [Preserves,frameOf,demands,places,labels]

private theorem changes :
    Covers (description m x) (description n y) ↔ Covers (fixed m x) (description n y) ∧ Bounded (Promises.effects m) (Promises.effects n) := by
  have split (xs ys zs : Wire.Object.Fields) : Covers (xs ++ ys) zs ↔ Covers xs zs ∧ Covers ys zs := by
    simp only [Covers,List.forall_mem_append]
  rw [description,split]
  cases eq : Promises.effects m <;> simp [Covers,Bounded,extra,fixed,Preserves]

theorem replacement : Entry (Promises.offer m x) (Promises.offer n y) ↔ Replaces m x n y := by
  rw [encoded,encoded,field_comparison (distinct m x) (distinct n y),changes,requirements,promises]
  simp [and_assoc]

def header (s : SourceScheme) := Vive.Surface.SyntaxJson.numericScheme s.unit.declarations[0]!

def Compatible (prior current : SourceScheme) :=
  Frame.Agree (header current) (header prior) ∧ prior.requirements.implies current.requirements

private theorem unique (s : SourceScheme) : ((supplied s).map Prod.fst).Nodup := by simp [supplied]

theorem compatibility : Entry (Promises.schemeOffer a) (Promises.schemeOffer b) ↔ Compatible a b := by
  rw [scheme,scheme,field_comparison (unique a) (unique b)]
  simp [Covers,supplied,Compatible,header,Preserves,arrays,Domain,numeric_roundtrip]

theorem numeric_only : ¬Entry (Promises.schemeOffer a) (Promises.offer n y) := by
  intro h
  rw [scheme,encoded,field_comparison (unique a) (distinct n y)] at h
  obtain ⟨_,m,_⟩ := h ("numeric",toJson a.requirements) (by simp [supplied])
  simp [extra,fixed] at m

theorem member_only : ¬Entry (Promises.offer m x) (Promises.schemeOffer b) := by
  intro h
  rw [encoded,scheme,field_comparison (distinct m x) (unique b)] at h
  obtain ⟨_,m,_⟩ := h ("trust",toJson m.abi.grants) (by simp [extra,fixed])
  simp [supplied] at m

namespace Replaces
variable (h : Replaces m x n y)
include h

private theorem retained (test : Member → Prop) (k : String) (id : ∀ v, k ∈ Promises.guarantees v ↔ test v) : test m → test n :=
  fun previous => (id n).mp (h.guarantees ((id m).mpr previous))

theorem noRefusal : m.withoutRefusal → n.withoutRefusal :=
  h.retained (·.withoutRefusal) "withoutRefusal" (fun _ => by simp [Contracts.guarantees])

theorem faultFree : m.mayFault = false → n.mayFault = false :=
  h.retained (·.mayFault = false) "faultFree" (fun _ => by simp [Contracts.guarantees])

theorem workerSafe : m.workerSafe → n.workerSafe :=
  h.retained (·.workerSafe) "workerSafe" (fun _ => by simp [Contracts.guarantees])

theorem isolated : m.abi.isolated → n.abi.isolated :=
  h.retained (·.abi.isolated) "isolated" (fun _ => by simp [Contracts.guarantees])

theorem deadlockFree : m.signature.deadlockFree → n.signature.deadlockFree :=
  h.retained (·.signature.deadlockFree) "deadlockFree" (fun _ => by simp [Contracts.guarantees])

end Replaces
end ViveProofs.Packages.Contracts
