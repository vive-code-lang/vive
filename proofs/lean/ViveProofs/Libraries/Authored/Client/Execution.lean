-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Client.Selection
import ViveProofs.Libraries.Authored.Report

/-! Share one interpretation of the consuming program among all
installed library procedures. Each proof still checks the original
request against the client's dispatch and the particular instance. -/
namespace ViveProofs.Libraries.Authored.Client
open Vive.Core Vive.Compiler.Correspondence
variable {lib : Inventory files} {s : Root lib.checked root} {q : Query lib}

abbrev Root.Model (r : Root input root) := Selection.Instance.Meaning input r.graph r.names root
def Root.interpret (r : Root input root) : Result r.Model :=
  Selection.interpret (Selection.standalone input) input r.graph r.names root root

/-- The ordinary worker can be a private physical split of a public
exclusive slice. Methods use their request before dispatch. -/
def Installed.source (i : Installed s q) := if q.proc.isMethod then request q else i.val.inst

abbrev Installed.Instance (i : Installed s q) :=
  {c : Selection.Instance.Certificate lib.checked s.graph s.names i.source i.val.proc // c.choice = i.val.inst}

def Installed.execution (i : Installed s q) (model : Result s.Model := s.interpret) : Result i.Instance := do
  let m ← model
  let b := i.val
  have found : s.graph.findProc? b.proc.decl.name = some b.proc := by
    rw [(TypeGrowth.owner b.found).2]
    exact b.found
  let c ← Selection.Instance.certify i.source found (← m.atWorker b.proc.decl.name)
  if h : c.choice == b.inst then return ⟨c,eq_of_beq h⟩
  throw s!"{b.symbol}: proposed {b.inst.spelling}, selected {c.choice.spelling}"

theorem Installed.Instance.original {i : Installed s q} (proof : i.Instance) :
    ∃ inst, Selection.Original proof.val.model.context i.val.inst (Vive.Compiler.Package.Body.pack i.val.before) inst ∧
      proof.val.model.meaning.findProc? i.val.proc.decl.name = some inst ∧
      Alignment.Body proof.val.model.meaning s.graph proof.val.model.forward.names inst i.val.proc := by
  obtain ⟨_,b,at_,original,found,body⟩ := proof.val.implementation
  rw [proof.property] at at_ original
  cases Option.some.inj (at_.symm.trans i.val.named)
  exact ⟨b,original,found,body⟩

open Vive.JsonOutput (object encode)
def execution (i : Installed s q) (model : Result s.Model) := match i.execution model with
  | .error why => object [("status",.string "open"),("reason",encode why)]
  | .ok c => Instances.verified c.val

theorem execution_issued (i : Installed s q) (model : Result s.Model) (ok : positive (execution i model)) :
    ∃ c : i.Instance, i.execution model = .ok c ∧ execution i model = Instances.verified c.val := by
  cases h : i.execution model with
  | error _ => simp [execution,h,positive,List.lookup] at ok
  | ok c => exact ⟨c,rfl,by simp [execution,h]⟩

end ViveProofs.Libraries.Authored.Client
