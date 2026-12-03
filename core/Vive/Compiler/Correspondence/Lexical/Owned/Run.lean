-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Path
import Vive.Compiler.Correspondence.Lexical.Owned.Family

/-! Recover a lexical call tree and its complete state transition
from an ordinary serial history. At each internal call the stack
prefix supplies the representation of each temporary word or byte view. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference Machine

def InertInputs (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (root : CheckedProc) (args : Slots)
    (mem : Memory) (state : σ) :=
  ∀ {f stack m h}, Provider.Prefix p policy oracle root args mem state f stack m h → Inert f.proc f.slots

private theorem target (hit : findProc p name = .ok q) : q ∈ p.procs ∧ q.decl.name = name := by
  have eq := List.find?_some (Provider.resolved hit)
  exact ⟨List.mem_of_find?_eq_some (Provider.resolved hit),beq_iff_eq.mp eq⟩

variable {policy : RunPolicy}

private theorem Family.nested {pc : Nat} (family : Family prog p) (inside : q ∈ p.procs)
    (fetch : q.code[pc]? = some (.step (.call name types xs ws) yes no))
    (pre : prepareCall s xs ws = .ok (some (actual,parents))) (found : findProc p name = .ok child)
    (local_ : child.decl.nativeLeaf.isSome = false)
    (body : Marked.History p policy oracle child 0 (entrySlots child actual) m h children ok out n k)
    (childRun : ∀ {c}, child ∈ p.procs → prog.source child.decl.name = some c →
      Effects prog (External p policy oracle) m h children n k)
    (later : Effects prog (External p policy oracle) n k tail final state) :
    Effects prog (External p policy oracle) m h (⟨.procedure name,actual,ok,out⟩ :: tail) final state := by
  obtain ⟨registered,named⟩ := target found
  cases src : prog.source name with
  | none => exact .external src (.worker found local_ body.execution) later
  | some c =>
    have authored : prog.source child.decl.name = some c := by rw [named,src]
    obtain ⟨member⟩ := family.checked registered authored
    exact .helper (member.result family.layout src (member.arity inside fetch named pre) body)
      (childRun registered authored) later

theorem Family.threads (family : Family prog p) (inert : InertInputs p policy oracle root xs m₀ state)
    (seen : Marked.Observes p policy oracle q pc s m h calls point n k)
    (path : Provider.Prefix p policy oracle root xs m₀ state ⟨q,pc,s⟩ stack m h)
    (inside : q ∈ p.procs) (own : prog.source q.decl.name = some c) :
    Effects prog (External p policy oracle) m h calls n k := by
  induction seen generalizing stack c with
  | request | release | text | item | ret => exact .nil
  | jump fetch _ ih =>
    exact ih (stack := stack) (path.next (.ordinary (by simp [advance,fetch,pure,Except.pure]))) inside own
  | op fetch ran _ ih =>
    obtain ⟨member⟩ := family.checked inside own
    exact Effects.operation (member.allows fetch) (inert path) ran (ih (path.next (.ordinary (Marked.stepOp fetch ran))) inside own)
  | denied fetch pre _ ih =>
    exact ih (stack := stack) (path.next (.ordinary (by simp [advance,fetch,pre,bind,Except.bind,pure,Except.pure]))) inside own
  | call fetch pre found local_ body _ childIH ih =>
    have entered := path.next (.ordinary (Marked.stepCall fetch pre found local_))
    exact family.nested inside fetch pre found local_ body
      (fun registered authored => childIH entered registered authored) (ih (resumed body entered) inside own)
  | native fetch pre found leaf reply _ ih =>
    obtain ⟨registered,named⟩ := target found
    refine .external ?_ (.native found leaf reply) (ih (path.next (.foreign (.dispatch fetch pre found leaf reply))) inside own)
    rw [←named]
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨member⟩ := family.checked registered hc
    rw [member.internal] at leaf
    contradiction

theorem Family.backward (family : Family prog p) (inert : InertInputs p policy oracle q args m h)
    (found : findProc p name = .ok q) (own : prog.source name = some c) (arity : args.size = q.decl.args.length)
    (seen : Provider.Execution p policy oracle (frame q args) [] m h (.returned ok slots) n k) :
    Produces prog (External p policy oracle) name args m h ok slots n k := by
  obtain ⟨inside,named⟩ := target found
  obtain ⟨trace,run⟩ := Marked.History.ofExecution seen
  have src : prog.source q.decl.name = some c := by rw [named,own]
  obtain ⟨member⟩ := family.checked inside src
  exact ⟨trace,member.result family.layout own arity run,family.threads inert run .begin inside src⟩

end Vive.Compiler.Correspondence.Lexical.Owned

