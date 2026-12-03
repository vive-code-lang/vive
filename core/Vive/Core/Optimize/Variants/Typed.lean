-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Variants.Origin
import Vive.Core.Reference.FrameOccupancy.Composition

/-! The checked frame supplies the valid tag bound at each prefix,
    even for a value introduced by a separately bound provider. -/
namespace Vive.Core.Optimizer.Variants
open Reference FrameOccupancy.Composition

private theorem shape (hit : count? rs ty = some n) :
    layout rs ty = .opaque ∨ ∃ tags, layout rs ty = .choice tags ∧ tags.length = n := by
  cases ty <;> try contradiction
  case named name args =>
    obtain ⟨r,decl,selected⟩ := Option.bind_eq_some.mp hit
    split at selected <;> try contradiction
    rename_i cases_
    cases selected
    simp only [layout,decl,cases_]
    split
    · exact .inl rfl
    · exact .inr ⟨_,rfl,by simp⟩

private theorem below (hit : count? rs ty = some n) (typed_ : Shaped rs (layout rs ty) v)
    (found : tag v = some k) : k < n := by
  rcases shape hit with opaque_ | ⟨tags,alt,rfl⟩
  · rw [opaque_] at typed_
    cases typed_ ; contradiction
  · rw [alt] at typed_
    cases typed_ with
    | choice selected _ =>
      cases found
      exact (List.getElem?_eq_some_iff.mp selected).1

private theorem extracted (seen : tag (.reference v) = some k) : tag v = some k := by
  unfold tag at seen
  split at seen <;> try contradiction
  rename_i eq
  cases eq; cases seen; rfl

theorem tag_lt (hit : count? rs ty.referent = some n) (typed_ : Shaped rs (layout rs ty) v)
    (found : tag v = some k) : k < n := by
  cases ty <;> try contradiction
  case named => exact below hit typed_ found
  case ref t =>
    cases typed_ with
    | reference view => exact below hit view (extracted found)

theorem within {p : Checked} {frame : Machine.Frame} (width : alternatives? p.records frame.proc i = some n)
    (cert : Certificate src p root hosted) (resolved : p.findProc? root = some first)
    (input : Inputs p.records first.decl args)
    (state : Provider.Current p policy (Supply p.records) first (entrySlots first args) frame stack) :
    Holds i (allTags n) frame.slots := by
  intro k h
  obtain ⟨v,seen,val⟩ := Option.bind_eq_some.mp h
  have got : liveAt frame.slots i = .ok v := by rw [liveAt,seen]
  exact (by simpa using tag_lt width (cert.value resolved input state got) val)

theorem observed_case {p : Checked} {q : CheckedProc}
    (cert : Certificate src p root hosted) (resolved : p.findProc? root = some first)
    (input : Inputs p.records first.decl args)
    (state : Provider.Current p policy (Supply p.records) first (entrySlots first args) ⟨q,pc,s⟩ stack)
    (fixed : (decisions p.records q)[pc]?.join = some take)
    (site : q.code[pc]? = some (.step (.caseOf i t fs b) y n))
    (ran : runOp policy s mem (.caseOf i t fs b) = .ok out) : out.ok = take := by
  obtain ⟨k,read,eq⟩ := examined ran
  obtain ⟨start,saved,history⟩ := state
  refine eq.symm.trans (decided (issued _ _ site fixed) ?_ history read)
  intro width actual j slots prior
  exact within (frame := ⟨q,j,slots⟩) actual cert resolved input ⟨start,saved,prior⟩

end Vive.Core.Optimizer.Variants
