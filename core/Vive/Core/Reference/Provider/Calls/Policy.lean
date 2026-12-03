-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Calls.Boundary
import Vive.Core.CallEffects

/-! Actual calls made under the compiler's transitive effect policy.
    Concurrency requires a threadsafe leaf or a worker-safe import.
    Isolation permits only linked imports carrying the isolation grant. -/
namespace Vive.Core.Reference.Provider.Calls

def granted (policy : CallPolicy) (safe : Bool) : NativeLeaf → Prop
  | .linked w => w.mayFault = false ∧ (policy != .noFault → w.workerSafe) ∧ (policy == .isolated → w.isolated)
  | _ => (policy == .isolated) = false ∧ (policy == .concurrent → safe)

private theorem builtin (valid : CheckedProc.violation? q policy types = .ok none)
    (decl : q.decl.nativeLeaf = some leaf) : granted policy q.decl.threadSafeForeign leaf := by
  cases leaf with
  | linked w =>
    refine ⟨?_,?_,?_⟩
    · cases fault : w.mayFault
      · rfl
      · simp [CheckedProc.violation?,decl,fault,bind,Except.bind,pure,Except.pure] at valid
    · intro asked
      apply Decidable.byContradiction
      intro x
      have blocked : w.workerSafe = false := Bool.eq_false_iff.mpr x
      cases fault : w.mayFault <;> simp [CheckedProc.violation?,decl,asked,blocked,fault,bind,Except.bind,pure,Except.pure] at valid
    · intro asked
      apply Decidable.byContradiction
      intro x
      have blocked : w.isolated = false := Bool.eq_false_iff.mpr x
      cases fault : w.mayFault <;> cases unsafe_ : (policy != .noFault && !w.workerSafe) <;>
        simp [CheckedProc.violation?,decl,asked,blocked,fault,unsafe_,bind,Except.bind,pure,Except.pure] at valid
  | _ =>
    unfold granted
    cases isolated : (policy == .isolated)
    · refine ⟨rfl,fun concur => ?_⟩
      cases safe : q.decl.threadSafeForeign
      · simp [CheckedProc.violation?,decl,isolated,concur,safe,bind,Except.bind,pure,Except.pure] at valid
      · rfl
    · simp [CheckedProc.violation?,decl,isolated,bind,Except.bind,pure,Except.pure] at valid

def allows (r : CallRestrictions) (key : String) := key ∉ r.blocked

theorem policy_closed {r : CallRestrictions} (pass : r.Closed kind p.procs) : Closed p (allows r) := by
  intro q mem name ts ok used
  obtain ⟨_,sites,load,edge⟩ := pass q mem ok
  exact edge _ ((CheckedProc.callSites_iff load).mpr used)

theorem provider_granted {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (path : Prefix p policy oracle q args m h f stack mem k)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y z))
    (target : Machine.findProc p name = .ok callee) (leaf : callee.decl.nativeLeaf = some native) :
    granted kind callee.decl.threadSafeForeign native := by
  have here := active code (policy_closed checked) source ok path
  have name_ := here.target code (policy_closed checked) site
  have found := resolved target
  rw [← Checked.findProc?_eq] at found
  rw [←name_of found] at name_
  exact builtin (checked _ (member_of found) name_).1 leaf

def Unlinked (p : Checked) (r : CallRestrictions) := ∀ q ∈ p.procs, allows r q.decl.name → ∀ w, q.decl.nativeLeaf ≠ some (.linked w)

theorem isolated {r : CallRestrictions} (unlinked : Unlinked p r) (checked : r.Closed .isolated p.procs)
    (mem : q ∈ p.procs) (ok : allows r q.decl.name) : q.decl.nativeLeaf = none := by
  cases decl : q.decl.nativeLeaf with
  | none => rfl
  | some l =>
    have g := builtin (checked _ mem ok).1 decl
    cases l with
    | linked w => exact (unlinked _ mem ok w decl).elim
    | _ => have no : true = false := g.1; contradiction

theorem isolated_iff {r : CallRestrictions} (code : LocalCode p) (unlinked : Unlinked p r)
    (checked : r.Closed .isolated p.procs) (source : p.findProc? root = some q) (ok : allows r root) :
    Execution p policy oracle (Machine.frame q args) [] m h result mem k ↔
      k = h ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (result,mem) :=
  ordinary_iff code (policy_closed checked) source ok (fun _ mem use => isolated unlinked checked mem use)

end Vive.Core.Reference.Provider.Calls
