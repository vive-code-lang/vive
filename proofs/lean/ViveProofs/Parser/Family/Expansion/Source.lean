-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Expansion.Stages
import ViveProofs.Parser.Family.Directive.File

/-! Exact outcomes of the public preprocessing call. The request
    comes from a physical source row. Accepted generated text has
    the unique sequence of rows given by the two passes. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow TemplateScope expandFamilies)
open Vive.Surface.Frame.FamilyPass (Prepared prepare)
open Fragment (Tree Roots leaves packed)

namespace Expansion
open Vive.Source (expandFrame)
open Directive (Requested)

def File (file : Option String) (src : String) (deps : TemplateScope) (rows : List ExpandedRow)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Requested src ∧ Generated (file.getD "<source>") src deps rows codes

def mark (file : Option String) (deps : TemplateScope) (e : Vive.Surface.Frame.Expansion) :=
  let localFamilyFile := file.filter fun path => !deps.direct.fold (fun conflict _ family => conflict || family.file == path) false
  {e with localFamilyFile}

def capturedRows (file : Option String) (deps : TemplateScope) (rows : List ExpandedRow) := mark file deps (packed rows)

private theorem mark_ok (e : Except String (Option Vive.Surface.Frame.Expansion)) :
    (do return (← e).map (mark file deps)) = .ok (some out) ↔
      ∃ x, e = .ok (some x) ∧ mark file deps x = out := by
  cases e with
  | error msg => simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
  | ok x => cases x <;> simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

private theorem mark_none (e : Except String (Option Vive.Surface.Frame.Expansion)) :
    (do return (← e).map (mark file deps)) = .ok none ↔ e = .ok none := by
  cases e with
  | error msg => simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
  | ok x => cases x <;> simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

private theorem mark_error (e : Except String (Option Vive.Surface.Frame.Expansion)) :
    (do return (← e).map (mark file deps)) = .error msg ↔ e = .error msg := by
  cases e <;> simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

theorem source_iff : expandFrame file src deps codes = .ok (some out) ↔ ∃ rows, File file src deps rows codes ∧ capturedRows file deps rows = out := by
  by_cases found : Requested src
  · rw [Directive.expand found]
    change (do return (← expandFamilies (file.getD "<source>") src deps codes).map (mark file deps)) = .ok (some out) ↔ _
    rw [mark_ok]
    simp only [generated_iff,File,found,true_and,capturedRows]
    constructor
    · rintro ⟨_,⟨rows,valid,rfl⟩,eq⟩; exact ⟨rows,valid,eq⟩
    · rintro ⟨rows,valid,eq⟩; exact ⟨_,⟨rows,valid,rfl⟩,eq⟩
  · rw [Directive.direct found]; simp [File,found]

theorem original_iff : expandFrame file src deps codes = .ok none ↔ ¬Requested src ∨ Plain (file.getD "<source>") src deps codes := by
  by_cases found : Requested src
  · rw [Directive.expand found]
    change (do return (← expandFamilies (file.getD "<source>") src deps codes).map (mark file deps)) = .ok none ↔ _
    rw [mark_none,plain_iff]; simp [found]
  · rw [Directive.direct found]; simp [found]

theorem error_iff : expandFrame file src deps codes = .error msg ↔ Requested src ∧ Failure (file.getD "<source>") src deps msg codes := by
  by_cases found : Requested src
  · rw [Directive.expand found]
    change (do return (← expandFamilies (file.getD "<source>") src deps codes).map (mark file deps)) = .error msg ↔ _
    rw [mark_error,failure_iff]; simp [found]
  · rw [Directive.direct found]; simp [found]

theorem File.unique (h : File file src deps rows codes) (k : File file src deps other codes) : rows = other := by
  obtain ⟨_,_,_,a,_,_,one,rfl⟩ := h
  obtain ⟨_,_,_,b,_,_,two,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := a.unique b
  rw [Except.ok.inj (one.symm.trans two)]

theorem site_iff (file_ : File file src deps rows codes) (accepted : expandFrame file src deps codes = .ok (some out)) :
    out.site? (k+1) = some origin ↔ ∃ r, rows[k]? = some r ∧ r.origin = origin := by
  obtain ⟨xs,prepared,rfl⟩ := source_iff.mp accepted
  change (packed xs).site? (k+1) = some origin ↔ _
  rw [file_.unique prepared,Fragment.site_iff]

theorem Trace.remaining (h : Trace path src deps p ts codes) (mem : r ∈ leaves ts) (trigger : Fragment.Invokes r) :
    ∃ i, Fragment.Protected p (i+1) ∧ p.rows[i]? = some r := by
  obtain ⟨i,yes,eq⟩ := Fragment.Series.remaining h.fragments mem trigger
  obtain ⟨x,_,raw,_,keep⟩ := (Fragment.adapted_rows _ _).member eq
  have stop := keep ((Fragment.mask p _).mpr yes) (Fragment.invokes_iff.mpr trigger)
  subst x
  exact ⟨i,by simpa [Nat.add_comm] using yes,by simpa using raw⟩

end Expansion

end ViveProofs.Parser.Family
