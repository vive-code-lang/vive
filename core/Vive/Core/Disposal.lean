import Vive.Core.Requirements.Structural
import Vive.Core.CallEffects
import Vive.Core.Requirements.Predicate

namespace Vive.Core

namespace Disposal

/-- The disposal sites in a procedure contribute the permissions needed on
    its caller's type arguments. Concrete obligations cannot contribute one. -/
def requirements (records : List Record) : List (String × Ty) → Result (List String)
  | [] => .ok []
  | (loc, t) :: rest => match t.dropParams records with
    | none => .error s!"{loc}: {Requirements.Property.dispose.refusal t}"
    | some params => match requirements records rest with
      | .error msg => .error msg
      | .ok later => .ok (params ++ later)

theorem requirements_sound (accepted : requirements records sites = .ok permitted)
    (selected : (loc, t) ∈ sites) :
    ∃ needed, t.dropParams records = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  induction sites generalizing permitted with
  | nil => simp at selected
  | cons site rest ih =>
    obtain ⟨headLoc, headTy⟩ := site
    cases head : headTy.dropParams records with
    | none => simp [requirements, head] at accepted
    | some first =>
      cases tail : requirements records rest with
      | error msg => simp [requirements, head, tail] at accepted
      | ok later =>
        have same : first ++ later = permitted := by simpa [requirements, head, tail] using accepted
        subst permitted
        rcases List.mem_cons.mp selected with here | after
        · cases here
          exact ⟨first, head, fun _ hn => List.mem_append.mpr (.inl hn)⟩
        · obtain ⟨deps, ok, contain⟩ := ih tail after
          exact ⟨deps, ok, fun n hn => List.mem_append.mpr (.inr (contain n hn))⟩

end Disposal
end Vive.Core
