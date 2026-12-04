-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Retention
import Vive.Core.Optimize.Elision.Provider

/-! Histories of ordinary byte workers also admit a staged return
    from a named leaf. The commit operation publishes exactly the
    slots indicated by the selected exit, retaining declared inputs. -/
namespace Vive.Core.Native.ViewC.Group
open Reference

def Staged (p : Checked) : Provider.Supply := fun d args flag out =>
  ∃ q, p.findProc? q.decl.name = some q ∧ q.decl = d ∧ d.nativeLeaf.isSome ∧
    args.size = d.args.length ∧ ∃ stages, out = Provider.commit d args stages flag

abbrev StagedPath (p : Checked) (policy : RunPolicy) := Provider.History p policy (Staged p)

abbrev Compatible (p : Checked) (supply : Provider.Supply) :=
  ∀ d xs ok out, Staged p d xs ok out → supply d xs ok out

theorem StagedPath.transport (path : StagedPath p policy q start pc s) (compatible : Compatible p supply) :
    Provider.History p policy supply q start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ ins prior => exact .jump prior ins
  | op _ ins ran prior => exact .op prior ins ran
  | denied _ site eligible prior => exact .denied prior site eligible
  | scheduled _ site ran prior => exact .scheduled prior site ran
  | windowRefused _ ins refusal prior => exact .windowRefused prior ins refusal
  | call _ ins prep found _ ret prior body => exact .call prior ins prep found body ret
  | native _ ins prep found leaf given prior => exact .native prior ins prep found leaf (compatible _ _ _ _ given)

theorem StagedPath.preserves (path : StagedPath p policy q start pc s) (c : Transfers.Retention p seeds) :
    Provider.History p policy c.supply q start pc s := by
  apply path.transport
  rintro _ _ _ _ ⟨_,found,rfl,leaf,len,_,rfl⟩
  exact c.staged found leaf len

theorem anyResponse : Compatible p (fun _ _ _ _ => True) := fun _ _ _ _ _ => True.intro

/-- The extent plan relies only on inputs that a native return
    retains on both exits. -/
def RetainsInputs (p : Checked) (inputs : InputPlan) :=
  ∀ q ∈ p.procs, q.decl.nativeLeaf.isSome → ∀ i ∈ inputs.getD q.decl.name [], Transfers.promised q.decl i

instance : Decidable (RetainsInputs p inputs) := by unfold RetainsInputs; infer_instance

theorem RetainsInputs.agree (h : RetainsInputs p inputs) : inputs.Agrees (Staged p) := by
  rintro _ args ok _ ⟨q,found,rfl,leaf,len,stages,rfl⟩ i used
  have chosen : p.procs.find? (·.decl.name == q.decl.name) = some q := by simpa using found
  have keep := (Bool.and_eq_true_iff.mp (h q (List.mem_of_find?_eq_some chosen) leaf i used)).2
  cases pos : q.decl.args[i]? <;> simp [pos] at keep
  have inside : i < args.size := len.symm ▸ (List.getElem?_eq_some_iff.mp pos).1
  have out : i < (Provider.commit q.decl args stages ok).size := by simpa [Provider.commit,len] using inside
  have eq : (Provider.commit q.decl args stages ok)[i]! = args[i]! := by
    rw [Provider.commit_at pos]
    cases ok <;> simp [keep.1.1,keep.1.2,keep.2]
  simpa [out,inside,getElem!_pos] using congrArg some eq

end Vive.Core.Native.ViewC.Group
