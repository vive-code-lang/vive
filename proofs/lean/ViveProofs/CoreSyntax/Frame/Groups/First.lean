-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Trace

/-! First-name lookup identifies each branded input itself when
    expanded names are unique. A conflicting earlier name would
    assign two output formals the same name. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameCalls (Proc Slot)
open Vive.Source (Formal)
open Vive.Frontend.Layouts (groupNames)
open Layouts (Matches)

def label (t : Formal) := t.brand.map (fun b => (b.frame,b.index))

theorem Trace.identity (h : Trace fs ns s f) : label f = s.brand := by
  cases h
  · simp [label, *]
  · rfl

theorem Trace.assigned (h : Trace fs ns s f) (tag : s.brand ≠ none) : f.name = binding ns s.name := by
  cases h
  · exact False.elim (tag rfl)
  · rfl

private theorem plain_name (name_ : Header.Name n) : internal fs who ⟨n,none⟩ = n := by
  have full := (Text.filled n).mpr (fun e => identifier_nonempty name_ (String.ext e))
  simp [internal,output,Vive.FrameSyntax.hidden,full]

theorem Trace.initial (t : Trace fs (groupNames fs who) s f) (first : First who.slots s.name s) :
    f.name = binding (groupNames fs who) s.name := by
  cases t with
  | member => rfl
  | plain name_ _ =>
    unfold binding
    rw [writes first,plain_name name_]; rfl

private theorem lead {xs : List Slot} (m : s ∈ xs) : ∃ a ∈ xs, First xs s.name a := by
  cases hit : xs.find? (·.name == s.name) with
  | none =>
    have := List.find?_eq_none.mp hit s m
    simp at this
  | some a => exact ⟨a,List.mem_of_find?_eq_some hit,first_iff.mp hit⟩

private theorem slot_eq {s t : Slot} (id_ : s.name = t.name) (b : s.brand = t.brand) : s = t := by
  cases s; cases t; cases id_; cases b; rfl

theorem first_tagged {who : Proc} (corr : Matches (Trace fs (groupNames fs who)) who.slots formals_)
    (unique : (formals_.map Formal.name).Nodup) (s : Slot) (m : s ∈ who.slots) (marked_ : s.brand ≠ none) :
    First who.slots s.name s := by
  obtain ⟨a,has,first⟩ := lead m
  obtain ⟨x,x_,xrep⟩ := corr.target has
  obtain ⟨y,y_,yrep⟩ := corr.target m
  have source := first.1
  have same : x.name = y.name := by
    rw [xrep.initial (source.symm ▸ first),yrep.assigned marked_,source]
  have same_ := projected unique x_ y_ same
  have e := slot_eq source (xrep.identity.symm.trans ((congrArg label same_).trans yrep.identity))
  rwa [e] at first

end ViveProofs.CoreSyntax.Schemas.Groups

