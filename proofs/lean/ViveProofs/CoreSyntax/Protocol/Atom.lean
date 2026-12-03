-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Cut

/-! Individual header and cut markers. Every recognized word
    comes from one of the declared families, and each family
    member can be read in the complete standard scope. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.GrantSyntax
open Vive.Std.Primitives (grants grantCut?)
open Vive.Core.IR (Grants GrantCut GrantSide)

def Atom (label : α → String) (target : β → String) (text : String) :=
  text = "@tx" ∨ text = "@rx" ∨ (∃ p, text = "@pub:" ++ label p) ∨ ∃ t, text = "@txn:" ++ target t

def GrantWord := Atom publicationName transactionName
def CutWord := Atom sideName sideName

theorem Atom.marked (h : Atom p t w) : w.startsWith "@" := by
  rcases h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact (Text.startsWith_iff ..).mpr ⟨_,rfl⟩

theorem Atom.only (h : Atom p t w) : Only [w] := by
  simpa [Only] using h.marked

private theorem side_map (h : Choice raw val) : ∃ s : Option GrantSide, raw = s.map sideName := by
  rcases h with ⟨rfl,_⟩ | rfl
  · exact ⟨none,rfl⟩
  · exact ⟨some val,rfl⟩

theorem listed {ls : α → String} {rs : β → String} {p : Option α} {t : Option β}
    (mem : w ∈ listing ends (p.map ls) (t.map rs)) : Atom ls rs w := by
  simp only [listing,List.mem_append] at mem
  rcases mem with (ep | pub) | txn
  · have e : w = "@tx" ∨ w = "@rx" := by
      cases ends with
      | mk tx rx => cases tx <;> cases rx <;> simp_all [endpointWords]
    exact e.imp_right Or.inl
  · cases p with
    | none => contradiction
    | some x => exact .inr (.inr (.inl ⟨x,List.mem_singleton.mp pub⟩))
  · cases t with
    | none => contradiction
    | some x => exact .inr (.inr (.inr ⟨x,List.mem_singleton.mp txn⟩))

theorem Written.atom (got : Written libs ws state) (mem : w ∈ ws) : GrantWord w := by
  have h := got.1.mem_iff.mp mem
  rw [grantWords_eq] at h
  exact listed h

theorem Cut.atom (found : Cut libs ws state) (mem : w ∈ ws) : CutWord w := by
  cases state with
  | none => cases found; contradiction
  | some _ =>
    obtain ⟨_,p,t,ordered,_,cp,ct⟩ := found
    obtain ⟨a,rfl⟩ := side_map cp
    obtain ⟨b,rfl⟩ := side_map ct
    exact listed (ordered.mem_iff.mp mem)

private theorem emitted (h : GrantWord w) : ∃ g, grantWords g = [w] := by
  rcases h with rfl | rfl | ⟨p,rfl⟩ | ⟨t,rfl⟩
  · exact ⟨{ends.tx := true},rfl⟩
  · exact ⟨{ends.rx := true},rfl⟩
  · exact ⟨{publication := some p},rfl⟩
  · exact ⟨{transaction := some t},rfl⟩

theorem grant_atom {w : String} :
    GrantWord w ↔ w.startsWith "@" ∧ ∃ g, grants Library.all [w] = .ok g := by
  constructor
  · intro h
    obtain ⟨g,words⟩ := emitted h
    exact ⟨h.marked,g,words ▸ roundtrip.mpr (available g)⟩
  · rintro ⟨sign,_,yes⟩
    exact ((grants_iff (by simpa [Only] using sign)).mp yes).atom (by simp)

private theorem fixed (s : Option GrantSide) : Choice (s.map sideName) (s.getD .left) := by cases s <;> simp [Choice]

private theorem one_cut (h : CutWord w) : ∃ g : GrantCut, Requested Library.all [w] g := by
  have build (ends : Vive.Channel.Rights) (p t : Option GrantSide)
      (issue : listing ends (p.map sideName) (t.map sideName) = [w]) : ∃ g : GrantCut, Requested Library.all [w] g := by
    refine ⟨⟨ends,p.getD .left,t.getD .left⟩,_,_,?_,?_,fixed p,fixed t⟩
    · rw [issue]
    · simp [Available,need,channel,Library.all]
  rcases h with rfl | rfl | ⟨p,rfl⟩ | ⟨t,rfl⟩
  · exact build {tx := true} none none rfl
  · exact build {rx := true} none none rfl
  · exact build {} (some p) none rfl
  · exact build {} none (some t) rfl

theorem cut_atom {w : String} :
    CutWord w ↔ w.startsWith "@" ∧ ∃ cut, grantCut? Library.all [w] = .ok cut := by
  constructor
  · intro yes
    obtain ⟨g,read⟩ := one_cut yes
    exact ⟨yes.marked,some g,(cut_iff yes.only).mpr ⟨List.cons_ne_nil _ _,read⟩⟩
  · rintro ⟨sign,_,yes⟩
    exact ((cut_iff (by simpa [Only] using sign)).mp yes).atom (by simp)

end ViveProofs.CoreSyntax.Protocol

