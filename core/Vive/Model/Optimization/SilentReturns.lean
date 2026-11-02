import Vive.Language
import Vive.Analysis.SilentReturns

namespace Vive.Model.Optimization.SilentReturns

open Vive.Analysis

open Language Vive.Analysis.SilentReturns

def graph (image : Image Op Cut) (p : Point) : Option Action :=
  match fetch image p.1 p.2 with
  | some (.ret b) => some (.ret b)
  | some (.jump pc) => some (.jump pc)
  | some (.tail callee) => some (.tail callee)
  | _ => none

private def instruction : Action → Instr Op Cut
  | .ret b => .ret b
  | .jump pc => .jump pc
  | .tail callee => .tail callee

private theorem fetch_action (h : graph image p = some action) :
    fetch image p.1 p.2 = some (instruction action) := by
  unfold graph at h
  split at h <;> simp_all [instruction]
  all_goals subst action <;> rfl

/-- Any schedule of the certified length reaches the same result with the
    original child frame and store. No primitive, branch choice or join runs. -/
theorem Path.runs {image : Image Op Cut} (path : Path (graph image) p b)
    (rt : Runtime X Op Cut E G) (x : X) (g : G) :
    ∃ n, ∀ turns : List (Turn E), turns.length = n →
      run rt image (.active p.1 p.2 x) g turns = some (.returned b x,g) := by
  induction path with
  | ret source =>
    refine ⟨1,?_⟩
    intro turns length
    cases turns with
    | nil => simp at length
    | cons first rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      have source := fetch_action source
      simp [run,step,source,instruction,dispatch]
  | jump source _ ih | tail source _ ih =>
    obtain ⟨n,done⟩ := ih
    refine ⟨n+1,?_⟩
    intro turns length
    cases turns with
    | nil => simp at length
    | cons first rest =>
      have source := fetch_action source
      simpa [run,step,source,instruction,dispatch] using done rest (by simpa using length)

end Vive.Model.Optimization.SilentReturns
