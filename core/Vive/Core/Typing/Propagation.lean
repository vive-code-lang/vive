-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Propagation
import Vive.Core.Typing.Contexts
import Vive.Core.Typing.Check

/-! Core typing infers incoming frames and vacancies over its declared
    instruction edges. The generic solver decides finite saturation. -/
namespace Vive.Core.Typing
open Analysis

abbrev Decision {α : Type} (yes : α → Prop) (no : Prop := ∀ x, ¬yes x) :=
  Propagation.Decision Failure yes no

namespace Flow

abbrev Table := Propagation.Table Point
abbrev Demand := Propagation.Demand Point

private def demands (g : Env) (pc : Nat) (s : Point) : Instr → List Demand
  | .fault | .ret _ => []
  | .jump k => [(k,s)]
  | .step op y n =>
    (y,advance g s op true) ::
      (if refuses g pc s op then [(n,advance g s op false)] else []) ++
      (if preflight op then [(n,s)] else [])

private theorem demands_iff : (k,t) ∈ demands g pc s ins ↔ Next g pc s ins k t := by
  constructor
  · cases ins with
    | fault | ret _ => simp [demands]
    | jump _ => simp [demands]; rintro rfl rfl; exact .jump
    | step op y n =>
      simp [demands]
      rintro (⟨rfl,rfl⟩ | ⟨can,rfl,rfl⟩ | ⟨window,rfl,rfl⟩)
      · exact .success
      · exact .refusal can
      · exact preflight_edge window
  · intro edge
    cases edge <;> simp_all [demands,preflight]

def rules (g : Env) : Propagation.Rules Point Instr Failure where
  domain := Context.optional g
  initial := ⟨entry g, none⟩
  edge := Next g
  demands := demands g
  demands_iff := fun _ _ _ _ _ => demands_iff
  conflict := fun i => ⟨g.caller.name, i, "incompatible ownership states at join"⟩
  missing := fun i => ⟨g.caller.name, i, "missing branch target"⟩

abbrev tables (g : Env) := Propagation.tables (rules g)
abbrev Includes (g : Env) := Propagation.Includes (rules g)
abbrev start (g : Env) (code : Array Instr) := Propagation.start (rules g) code
abbrev Inferred (g : Env) := Propagation.Inferred (rules g)

def infer (g : Env) (code : Array Instr) : Decision (Inferred g code) :=
  Propagation.infer (rules g) code

end Flow
end Vive.Core.Typing
