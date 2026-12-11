-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Materialize
import Vive.Core.Result

/-! Package materialization keeps the checked source table for
    tools and emits groups for the selected local bodies. The
    original pipeline supplies the complete physical layout map. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs RequiredUnits PhysicalMembers CompiledFiles Materialized SourceIndex SourcePaths localBodies materialize)
open Vive.Core.Result (bind_ok)

def stage (i : Inputs) (p : Pipeline) (targets : Std.HashMap String String) (providers : Provider.Plans) :=
  localBodies p (i.adapters p) targets providers

def frames (i : Inputs) (m : PhysicalMembers) (r : RequiredUnits) (p : Pipeline) (targets : Std.HashMap String String) :=
  m.frames p (r.symbol i.consumer targets)

def Lowering (i : Inputs) (m : PhysicalMembers) (r : RequiredUnits) (p : Pipeline) (targets : Std.HashMap String String)
    (sealed : Std.HashSet String) (out : CompiledFiles) :=
  ∃ providers wrappers names rows,
    (stage i p targets providers).lowerUnits (frames i m r p targets) = .ok rows ∧
      CompiledFiles.collect (SourcePaths.ofFiles i.localSources) wrappers names sealed m.signatures rows = .ok out

def Emitted (i : Inputs) (m : PhysicalMembers) (r : RequiredUnits) (p : Option Pipeline) (targets : Std.HashMap String String)
    (sealed : Std.HashSet String) (out : CompiledFiles) :=
  match p with
  | none => out = ({signatures := m.signatures} : CompiledFiles)
  | some pipeline => Lowering i m r pipeline targets sealed out

def Kept (i : Inputs) (env : TypeEnv) (on : Bool) (pipeline : Option Pipeline) (out : Option SourceIndex) :=
  if on then ∃ idx, out = some idx ∧ idx.units = i.units ∧ idx.types = env ∧
      idx.functions = (pipeline.map (·.checked.functions)).getD #[]
  else out = none

theorem materialized (ok : materialize i e p req ids targets m sealed keep = .ok out) :
    Kept i e keep p out.index? ∧ Emitted i m req p targets sealed out.toCompiledFiles := by
  unfold materialize at ok
  cases p with
  | none =>
    cases Except.ok.inj ok
    exact ⟨by cases keep <;> simp [Kept],rfl⟩
  | some p =>
    dsimp only at ok
    obtain ⟨providers,_,ok⟩ := bind_ok ok
    obtain ⟨wrappers,_,ok⟩ := bind_ok ok
    obtain ⟨rows,groups,ok⟩ := bind_ok ok
    obtain ⟨files,placed,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact ⟨by cases keep <;> simp [Kept],providers,_,_,rows,groups,placed⟩

theorem retained (ok : materialize i e (some p) req ids targets m sealed true = .ok out) :
    ∃ idx, out.index? = some idx ∧ idx.units = i.units ∧ idx.types = e ∧ idx.functions = p.checked.functions :=
  (materialized ok).1

end ViveProofs.Inference.Package.Workers
