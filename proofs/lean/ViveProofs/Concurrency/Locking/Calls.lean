-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Rules

/-! An ordinary callee inherits its caller's held bit. Each
    discovered exit sends its own status and lock state back
    to the caller. A provider has the declared lock transition
    on each exit. Failed window preparation retains the bit. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {tab : Table} {p : Checked} {q : CheckedProc}

def Resumes (tab : Table) (caller : String) (before : Bool) (y n : Nat) (target : String) (start : Bool) :=
  ∀ tag held, Exit tab target start tag held → Site tab caller before (if tag then y else n) held

def Native (tab : Table) (name : String) (before held : Bool) (d : Proc) (y n : Nat) :=
  ∃ k, kind d = some k ∧ k.allowed held ∧ ∀ tag, Site tab name before (if tag then y else n) (k.after held tag)

structure Called (tab : Table) (name : String) (before held : Bool) (callee : CheckedProc) (ws : List CallWindow) (y n : Nat) : Prop where
  refused : ws ≠ [] → Site tab name before n held
  entered : callee.decl.nativeLeaf.isSome = false → Site tab callee.decl.name held 0 held ∧
    Resumes tab name before y n callee.decl.name held
  native : callee.decl.nativeLeaf.isSome → Native tab name before held callee.decl y n

private theorem outgoing (ret : Exit tab name input tag held) :
    point (if tag then y else n) held ∈ continuations tab point name input y n := by
  unfold continuations
  refine List.mem_flatMap.mpr ⟨tag,by cases tag <;> simp,List.mem_filterMap.mpr ⟨held,by cases held <;> simp,?_⟩⟩
  exact if_pos ret

private theorem native_ok (seen : Has tab (Locking.native (Fact.site name before) held q y n)) :
    Native tab name before held q.decl y n := by
  unfold Locking.native at seen
  split at seen
  · exact (Has.error seen).elim
  · rename_i k eq
    split at seen
    · rename_i ok
      refine ⟨k,eq,ok,?_⟩
      intro tag
      cases tag <;> apply Has.ok.mp seen <;> simp
    · exact (Has.error seen).elim

private theorem called (seen : Has tab (call tab (Fact.site name before) held q ws y n)) :
    Called tab name before held q ws y n := by
  obtain ⟨_,result,allowed⟩ := seen
  obtain ⟨edges,built,final_⟩ := Result.bind_ok result
  cases final_
  unfold Locking.target at built
  have terms : ∀ fact ∈ edges, tab.contains fact = true := by
    intro fact mem
    exact allowed fact (by split <;> simp [mem])
  constructor
  · intro ne
    exact allowed _ (by simp [ne])
  · intro local_
    simp only [local_,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Except.ok.injEq] at built
    subst edges
    exact ⟨terms _ List.mem_cons_self,fun _ _ ret => terms _ (List.mem_cons_of_mem _ (outgoing ret))⟩
  · intro leaf
    rw [if_pos leaf] at built
    exact native_ok ⟨_,built,terms⟩

theorem Rule.calls (rule : Rule p tab q start pc held (.step (.call name ts xs ws) y n)) :
    ∃ child, p.procedure name = .ok child ∧ Called tab q.decl.name start held child ws y n := by
  obtain ⟨_,run,edges⟩ := rule
  obtain ⟨child,get,rest⟩ := Result.bind_ok run
  exact ⟨child,get,called ⟨_,rest,edges⟩⟩

theorem Rule.called (rule : Rule p tab q start pc held (.step (.call name ts xs ws) y n)) (hit : p.procedure name = .ok child) :
    Called tab q.decl.name start held child ws y n := by
  obtain ⟨_,found,info⟩ := rule.calls
  cases Except.ok.inj (hit.symm.trans found)
  exact info

end ViveProofs.Concurrency.Locking
