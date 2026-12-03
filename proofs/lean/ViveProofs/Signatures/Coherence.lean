-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Required
import ViveProofs.Signatures.Loading
import ViveProofs.Signatures.Projection

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

open Vive.Core.Result (bind_ok)

/-- The key of a serialized member names the declaration it recovers. The
    numeric table is disjoint and consists only of checked required bodies.
    Hidden finalizers belong to the ordinary member table. -/
structure Coherent (m : Interface) : Prop where
  named : ∀ (k : String) f, m.members[k]? = some f → f.name.text = k
  schemes : ∀ (k : String) s, m.schemes[k]? = some s →
    k ∉ m.members ∧ ∃ row d, d.name.text = k ∧ Definition m.path m.name m.origin row d s
  finalizers : ∀ k ∈ m.privateFinalizers, k ∈ m.members

private theorem base (pass : baseFromApi api = .ok m) : Coherent m := by
  obtain ⟨_,members,schemes,hidden⟩ := Loading.initial pass
  exact ⟨by simp [members], by simp [schemes], by simp [hidden]⟩

private theorem insert (pass : Interface.insertMember m f = .ok out) (h : Coherent m) :
    Coherent out ∧ f.name.text ∈ out.members := by
  obtain ⟨_,_,absent,rfl⟩ := Loading.inserted pass
  refine ⟨⟨?_,?_,?_⟩, by simp⟩
  · intro k g hit
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hit
    split at hit
    · cases hit; assumption
    · exact h.named k g hit
  · intro k s hit
    obtain ⟨outside,src⟩ := h.schemes k s hit
    have ne : f.name.text ≠ k := by
      intro eq
      have here : m.schemes[k]? = some s := hit
      rw [eq,here] at absent
      cases absent
    exact ⟨by simp [outside,ne], src⟩
  · intro k hidden
    have := h.finalizers k hidden
    simp [this]

private theorem read_member (pass : Interface.readMember m f = .ok out) (h : Coherent m) : Coherent out := by
  obtain ⟨_,_,passed⟩ := bind_ok pass
  exact (insert passed h).1

private theorem read_final (pass : Interface.readFinalizer m row = .ok out) (h : Coherent m) : Coherent out := by
  obtain ⟨f,_,passed⟩ := bind_ok pass
  obtain ⟨next,ins,ok⟩ := bind_ok passed
  obtain ⟨coherent,member⟩ := insert ins h
  cases ok
  refine ⟨coherent.named,coherent.schemes,?_⟩
  intro k hidden
  simp only [Array.mem_push] at hidden
  rcases hidden with before | rfl
  · exact coherent.finalizers _ before
  · exact member

private theorem read_required (pass : Interface.readRequired m row = .ok out) (h : Coherent m) :
    Coherent out := by
  obtain ⟨d,p,fresh,defn,rfl⟩ := required pass
  refine ⟨h.named,?_,h.finalizers⟩
  intro k s hit
  change (m.schemes.insert d.name.text p)[k]? = some s at hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i name
    have : d.name.text = k := beq_iff_eq.mp name
    subst k
    cases hit
    exact ⟨fresh.2,_,d,rfl,defn⟩
  · exact h.schemes k s hit

private theorem fold_coherent (step : Interface → Json → Result Interface)
    (preserves : ∀ {m row out}, step m row = .ok out → Coherent m → Coherent out)
    (xs : Array Json) (pass : xs.foldlM step m = .ok out) (h : Coherent m) : Coherent out := by
  rw [← Array.foldlM_toList] at pass
  generalize xs.toList = rows at pass
  induction rows generalizing m with
  | nil => cases pass; exact h
  | cons row rs ih =>
    rw [List.foldlM_cons] at pass
    obtain ⟨_,first,tail⟩ := bind_ok pass
    exact ih (preserves first h) tail

theorem coherent (pass : Interface.fromApi api = .ok m) : Coherent m := by
  obtain ⟨_,_,_,_,_,first,_,members,_,defs,finals⟩ := Loading.read pass
  have initial := fold_coherent _ read_member _ members (base first)
  have typed := fold_coherent _ read_required _ defs initial
  exact fold_coherent _ read_final _ finals typed

end ViveProofs.Signatures
