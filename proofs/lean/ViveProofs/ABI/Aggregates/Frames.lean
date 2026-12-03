-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Providers
import ViveProofs.ABI.Mapped.Bodies.Calls
import ViveProofs.Renderer.Hosted.Adapter

/-! Convert initialized scalar members of the aggregate frame into
the provider's ordered arguments and recover its published stages.
This uses the same parsed adapter and service as the scalar renderer. -/
namespace ViveProofs.ABI.Aggregates.Providers
open Vive.Core Native Native.MappedC Native.MappedC.Bodies Reference
open Native.MappedC.Bodies.Providers (receiver)
open ScalarC.Hosted (Adapter ports Port Direct)
open Vive.C.Mapped
open Body (Cells Space)
open Body.Providers (storage)
open ViveProofs.ABI.Mapped.Bodies (Holds Rep Same)
open Renderer.Hosted (Incoming Outgoing port_find port_live)
variable {schema : Schema} {space : Space} {mem : Memory} {c : Cells} {s : Slots} {q : CheckedProc}

private theorem wordType {i : Nat} {arg : Slot} (typed : Direct q.decl) (pos : q.decl.args[i]? = some arg) : arg.ty = .word := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp pos
  exact beq_iff_eq.mp (List.all_eq_true.mp typed.1 _ (List.getElem_mem _))

private theorem in_range (inside : i < s.size) : s[i]! = s[i]?.join := by
  rw [getElem!_pos s i inside,getElem?_pos s i inside]
  rfl

private theorem words (rep : Rep schema space mem .word x y) :
    ∃ n, x = some (.word n) ∧ y = some (.word n) := by
  cases rep
  exact ⟨_,rfl,rfl⟩

theorem incoming (typed : Direct q.decl) (held : Holds schema space mem (inputs q) c s) :
    Incoming (ports q.decl) s (storage c) := by
  intro i port pos
  refine ⟨_,rfl,?_⟩
  intro needed
  rw [ports,List.getElem?_map] at pos
  obtain ⟨slot,at_,rfl⟩ := Option.map_eq_some'.mp pos
  have fact : (i,.word) ∈ inputs q :=
    select_iff.mpr ⟨slot,at_,needed,by rw [wordType typed at_]; rfl⟩
  obtain ⟨n,read,logical⟩ := words (held fact)
  exact ⟨n,by simp [read,Body.payload],(in_range (held.within fact)).trans logical⟩

theorem outgoing (typed : Direct q.decl) (size : s.size = q.decl.args.length)
    (held : Outgoing (ports q.decl) ok s out) : Holds schema space mem (results q ok) (Body.recover c out) s := by
  intro i t fact
  obtain ⟨slot,at_,ready,sort⟩ := select_iff.mp fact
  rw [wordType typed at_] at sort
  cases Option.some.inj sort
  obtain ⟨_,read,available⟩ := held i _ (port_find at_)
  obtain ⟨n,rfl,logical⟩ := available (by simpa using ready)
  have inside : i < s.size := size.symm ▸ (List.getElem?_eq_some_iff.mp at_).1
  rw [in_range inside] at logical
  rw [logical]
  simp [Body.recover,read,Renderer.intWord_nat]
  exact .word

theorem retained (a : Adapter reg p texts name sym) (c : Cells) (r : Vive.C.Scalar.Foreign.Reply) :
    Same (receiver a) c (Body.recover c (a.handler.updated (storage c) r)) := by
  intro i stable
  have none_ : (a.handler.writes r.ok).lookup i = none := by
    simp only [receiver,Body.Providers.fixed,Bool.and_eq_true,Option.isNone_iff_eq_none] at stable
    cases r.ok
    · exact stable.2
    · exact stable.1
  simp only [Body.recover,Vive.C.Scalar.Foreign.Handler.updated,none_,Body.Providers.storage,Option.bind_some]
  cases h : c i with
  | none => rfl
  | some d => cases d <;> simp [Body.payload,Renderer.intWord_nat]

end ViveProofs.ABI.Aggregates.Providers
