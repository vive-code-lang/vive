-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Expansion.Stages
import ViveProofs.Parser.Family.Directive.File

/-! Exact outcomes of the public preprocessing call. The request
    comes from a physical source row. Accepted generated text has
    the unique sequence of rows given by the two passes. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies expandFamilies)
open Vive.Surface.Frame.FamilyPass (Prepared prepare)
open Vive.Surface.Frame.FamilyFragment (execute finish)
open Fragment (Tree Roots leaves packed)
open Vive.Core.Result (bind_ok)

namespace Expansion
open Vive.Source (expandFrame)
open Directive (Requested)

def File (file : Option String) (src : String) (deps : DeclarationFamilies) (rows : List ExpandedRow)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Requested src ∧ Generated (file.getD "<source>") src deps rows codes

theorem source_iff : expandFrame file src deps codes = .ok (some out) ↔ ∃ rows, File file src deps rows codes ∧ packed rows = out := by
  by_cases found : Requested src
  · rw [Directive.expand found,generated_iff]
    simp only [File,found,true_and]
  · rw [Directive.direct found]; simp [File,found]

theorem original_iff : expandFrame file src deps codes = .ok none ↔ ¬Requested src ∨ Plain (file.getD "<source>") src deps codes := by
  by_cases found : Requested src
  · rw [Directive.expand found,plain_iff]; simp [found]
  · rw [Directive.direct found]; simp [found]

theorem error_iff : expandFrame file src deps codes = .error msg ↔ Requested src ∧ Failure (file.getD "<source>") src deps msg codes := by
  by_cases found : Requested src
  · rw [Directive.expand found,failure_iff]; simp [found]
  · rw [Directive.direct found]; simp [found]

theorem File.unique (h : File file src deps rows codes) (k : File file src deps other codes) : rows = other := by
  obtain ⟨_,_,_,a,_,_,one,rfl⟩ := h
  obtain ⟨_,_,_,b,_,_,two,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := a.unique b
  rw [Except.ok.inj (one.symm.trans two)]

theorem site_iff (file_ : File file src deps rows codes) (accepted : expandFrame file src deps codes = .ok (some out)) :
    out.site? (k+1) = some origin ↔ ∃ r, rows[k]? = some r ∧ r.origin = origin := by
  obtain ⟨xs,prepared,rfl⟩ := source_iff.mp accepted
  rw [file_.unique prepared,Fragment.site_iff]

theorem Trace.remaining (h : Trace path src deps p ts codes) (mem : r ∈ leaves ts) (trigger : Fragment.Invokes r) :
    ∃ i, CoreSyntax.Comments.Masked (Fragment.examined src p) (i+1) ∧ p.rows[i]? = some r := by
  obtain ⟨i,yes,eq⟩ := Fragment.Series.remaining h.fragments mem trigger
  exact ⟨i,by simpa [Nat.add_comm] using yes,by simpa using eq⟩

end Expansion

end ViveProofs.Parser.Family
