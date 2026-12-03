-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Invocation
import Vive.Compiler.Correspondence.Lexical.Hereditary

/-! Generated procedures outside the authored call family can be
    visited in the caller's proof. Their contracts expose exactly
    the local execution of their selected body. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace Routes

abbrev Table := String → Option CheckedProc

def empty : Table := fun _ => none

def fromGraph (p : Checked) (authored : List String) : Table := fun n => do
  let q ← p.findProc? n
  if q.decl.name ∈ authored ∨ q.decl.nativeLeaf.isSome then none else return q

theorem memberName {n : String} (found : Machine.findProc p n = .ok q) : q.decl.name = n := by
  have seen : p.procs.find? (·.decl.name == n) = some q := by
    unfold Machine.findProc at found
    split at found <;> rename_i h <;> cases found
    rwa [Checked.findProc?_eq] at h
  have matched := List.find?_some seen
  exact eq_of_beq matched

theorem selected (h : fromGraph p names n = some q) :
    Machine.findProc p n = .ok q ∧ q.decl.name ∉ names ∧ q.decl.nativeLeaf = none := by
  cases e : p.findProc? n <;> simp [-Checked.findProc?_eq,fromGraph,e] at h
  obtain ⟨⟨fresh,internal⟩,rfl⟩ := h
  exact ⟨by simp [-Checked.findProc?_eq,Machine.findProc,e],fresh,internal⟩

def Transparent (routes : Table) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (calls : Contract σ) :=
  ∀ {name q}, routes name = some q → ∀ {args m host ret next last},
    Invoked p oracle calls name args (m,host) ret (next,last) ↔
      Activated p policy oracle calls (Machine.frame q args) m host ret next last

theorem transparent_empty : Transparent empty p policy oracle c := fun r => by cases r

theorem transparent {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {calls : Contract σ}
    (enter : entails calls (Activated p policy oracle calls))
    (leave : ∀ {f m host ret next last}, f.proc.decl.name ∉ names →
      Activated p policy oracle calls f m host ret next last → calls f m host ret next last) :
    Transparent (fromGraph p names) p policy oracle calls := by
  intro n q h args m host ret next last
  obtain ⟨sel,fresh,internal⟩ := selected h
  constructor
  · intro r
    cases r with
    | internal found _ body => cases Except.ok.inj (found.symm.trans sel); exact enter body
    | external found native _ => cases Except.ok.inj (found.symm.trans sel); simp [internal] at native
  · exact fun r => .internal sel internal (leave fresh r)

theorem actual : Transparent (fromGraph p names) p policy oracle (Region.Reference.actual p policy oracle) :=
  transparent actual_activated (fun _ h => Activated.actual (fun h => h) h)

end Routes

end Vive.Compiler.Correspondence.Lexical
