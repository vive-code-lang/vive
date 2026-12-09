-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Refusal

/-! The unused names in the finite family environment give a
    decreasing measure for descent. Siblings inherit their own
    copy of the parent's path. Every pending stack has a finite
    expansion forest or a finite refusal derivation. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

def candidateKeys (s : Vive.Surface.Frame.TemplateScope) :=
  s.direct.keys ++ s.published.candidates.get.keys

private theorem mem_keys {s : Vive.Surface.Frame.TemplateScope} (h : s.lookup? n = some d) : n ∈ candidateKeys s := by
  by_cases hit : n ∈ s.direct
  · simp [candidateKeys,hit]
  have absent : s.direct[n]? = none := by simpa using hit
  by_cases candidate : n ∈ s.published.candidates.get
  · simp [candidateKeys,candidate]
  · simp [Vive.Surface.Frame.TemplateScope.lookup?,absent,Vive.Surface.Frame.PublishedTemplates.lookup?,
      Vive.Surface.Frame.PublishedTemplates.providers,Std.HashMap.getD_eq_fallback candidate] at h

def available (fs : Context) (active : Active) :=
  (candidateKeys fs.families).filter fun name => !(active.parents.map Prod.fst).contains name

private theorem next : available fs (Active.enter active r u) = (available fs active).filter (· != u.name) := by
  unfold available
  rw [List.filter_filter]
  congr 1
  funext k
  simp [Active.enter,bne,BEq.beq,Bool.not_or]

theorem Call.remaining (h : Call path fs r active u) : u.name ∈ available fs active := by
  have member := mem_keys h.resolved.1
  simp [available,member,h.2]

theorem Call.smaller (h : Call path fs r active u) :
    (available fs (active.enter r u)).length < (available fs active).length := by
  rw [next,List.length_filter_lt_length_iff_exists]
  exact ⟨u.name,h.remaining,by simp⟩

theorem single (path : String) (fs : Context) (r : ExpandedRow) (active : Active) :
    Single path fs (r,active) := by
  by_cases paid : Called r active
  · cases pick : resolve path fs r active with
    | error msg => exact .inr ⟨msg,.first (.request paid (refused_iff.mp pick))⟩
    | ok u =>
      have c := resolve_iff.mp pick
      cases built : inserted u r (active.enter r u) [] with
      | error msg => exact .inr ⟨msg,.first (.render paid c (suppliedFailed_iff.mp built))⟩
      | ok ps =>
        obtain ⟨rows,typed,_⟩ := suppliedRows_iff.mp built
        have ok : Ready path fs r active u rows := ⟨paid,c,typed⟩
        have smaller := c.smaller
        have all : ∀ x ∈ under (active.enter r u) rows, Single path fs x := by
          intro x mem
          obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
          exact single path fs row (active.enter r u)
        rcases outcome_of_each _ all with ⟨children,tree⟩|⟨msg,error⟩
        · exact .inl ⟨_,.branch ok tree .empty⟩
        · exact .inr ⟨msg,.child ok error⟩
  · exact .inl ⟨.leaf r,.leaf paid .empty⟩
termination_by (available fs active).length

theorem outcome (path : String) (fs : Context) (ps : List Pending) : Outcome path fs ps :=
  outcome_of_each ps (fun x _ => single path fs x.1 x.2)

end Fragment

end ViveProofs.Parser.Family
