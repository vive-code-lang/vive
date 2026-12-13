-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Layout
import ViveProofs.CoreSyntax.Physical.Nominal.Origin
import ViveProofs.CoreSyntax.Delimiter

/-! The layout, origin, members and derivation suffix partition
    all source words after the nominal name, in that order. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Source (RecordMembers recordMembers)

def Members (source : List String) (m : RecordMembers) :=
  ∃ fields a b c d body, Peer source m.peer fields ∧ Representation fields m.reprC a ∧ Mark alignment a m.alignment b ∧
    Mark allocation b m.allocator c ∧ Disposal c m.disposer d ∧ Origin d m.anchor m.viaField m.paired body ∧
    Cut (· != "derive") body m.fields m.derives

theorem members (source : List String) : Members source (recordMembers source) := by
  unfold recordMembers Vive.Source.recordOptions Vive.Source.layoutOptions
  generalize hp : RecordMembers.peerFile source = r
  obtain ⟨peer,fields⟩ := r
  dsimp only
  generalize h₁ : RecordMembers.representation fields = r
  obtain ⟨v,a⟩ := r
  dsimp only
  generalize h₂ : RecordMembers.align a = r
  obtain ⟨n,b⟩ := r
  dsimp only
  generalize h₃ : RecordMembers.allocate b = r
  obtain ⟨p,c⟩ := r
  dsimp only
  generalize hd : RecordMembers.dispose c = r
  obtain ⟨q,d⟩ := r
  dsimp only
  generalize h₄ : RecordMembers.origins d = r
  obtain ⟨root,via,pair,body⟩ := r
  dsimp only
  generalize h₅ : body.span (· != "derive") = r
  obtain ⟨fs,suffix⟩ := r
  exact ⟨fields,a,b,c,d,body,peer_iff.mp hp,repr_iff.mp h₁,align_iff.mp h₂,allocate_iff.mp h₃,dispose_iff.mp hd,origins_iff.mp h₄,cut_iff.mp h₅⟩

theorem members_iff : recordMembers source = m ↔ Members source m := by
  constructor
  · rintro rfl; exact members _
  · rintro ⟨fields,a,b,c,d,body,peer,r,n,l,drop,o,cut⟩
    simp only [recordMembers,Vive.Source.recordOptions,Vive.Source.layoutOptions,peer_iff.mpr peer,repr_iff.mpr r,align_iff.mpr n,allocate_iff.mpr l,dispose_iff.mpr drop,origins_iff.mpr o,cut.read]

namespace Members

theorem words (h : Members s m) :
    s = writeMark peerWords m.peer ++ reprC m.reprC ++ writeMark alignment m.alignment ++ writeMark allocation m.allocator ++ writeMark disposal m.disposer ++
      originWords m.anchor m.viaField m.paired ++ m.fields ++ m.derives := by
  obtain ⟨fields,a,b,c,d,body,peer,r,n,l,drop,o,cut⟩ := h
  rw [peer.words,r.words,n.words,l.words,drop.words,o.words,cut.source]
  simp [List.append_assoc]

theorem exclusive (h : Members s m) : (m.anchor = none → m.viaField = none) ∧
    (m.anchor ≠ none → m.paired = none) := by
  rcases m with ⟨root,via,pair,_,_,_,_,_,_,_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := h
  cases o <;> simp

theorem derivations (h : Members s m) :
    "derive" ∉ m.fields ∧ (m.derives = [] ∨ ∃ ops, m.derives = "derive" :: ops) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cut⟩ := h
  refine ⟨fun k => by simpa using cut.items "derive" k,?_⟩
  cases eq : m.derives with
  | nil => exact .inl rfl
  | cons x xs =>
    have same : x = "derive" := by simpa using cut.stop x xs eq
    exact .inr ⟨xs,by rw [same]⟩

end Members
end ViveProofs.CoreSyntax.Physical.Nominal
