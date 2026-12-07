-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.MethodNames
import Vive.Core.Check.LoanLiveness.Exit
import ViveProofs.Typing.Allocation
import ViveProofs.Typing.Calls
import ViveProofs.Diagnostics.Sites.Path

/-! The first source batch computes the names of calls with no
    ordinary refusal before inserting lifetime ends. The emitted
    program retains the same per-procedure and method verdicts. -/
namespace ViveProofs.Typing.Producer

open Vive.Core
open Admission

private abbrev Set := Std.HashSet String

private def label (d : Proc) (code : Array Instr) : Option String :=
  if d.fixedExit code then some d.name else none

private def token : Result Body → Option String
  | .ok b => label b.decl b.code
  | .error _ => none

private def published (q : CheckedProc) := label q.decl q.code

private def input (o : Origin) := o.source.procs.map (resolveBody o.source o.scope o.raw.methods)

private theorem admitted (batch : Bodies) (hit : batch.inspect excluded (.ok b) = .ok q) :
    published q = label b.decl b.code := by
  obtain ⟨decl,graph,_⟩ := Bodies.inspection hit
  have plan := (Allocation.built b.decl b.code batch.signatures (fun _ => [])).fixed_exit b.decl
  simp only [published,label,decl,CheckedProc.code,graph,plan]

private theorem label_elaborate (b : Body) :
    let updated := b.elaborate callees quiet
    label updated.decl updated.code = label b.decl b.code := by
  have same : (b.elaborate callees quiet).decl.name = b.decl.name :=
    congrArg (·.name) (b.elaborate_contract (callees := callees) (quiet := quiet))
  have exit : (b.elaborate callees quiet).decl.fixedExit (b.elaborate callees quiet).code = b.decl.fixedExit b.code := by
    by_cases h : b.decl.nativeLeaf.isSome || b.decl.isMethod
    · simp only [Body.elaborate,if_pos h]
    simp only [Body.elaborate,if_neg h]
    exact Check.LoanLiveness.fixed_exit _ _ _ _
  simp [label,same,exit]

private theorem collected {o : Origin} (h : o.Produces p concrete excluded q) :
    q.procs.map published = (input o).map token := by
  have same := (inherit_undecorated (ByteLiterals.intern o.raw)).trans (intern_undecorated o.raw)
  have eq := congrArg (List.map published) same
  simp only [List.map_map] at eq
  change (Methods.inheritPromises (ByteLiterals.intern o.raw)).procs.map published = o.raw.procs.map published at eq
  rw [h.image,eq]
  have done := h.bodies
  change ((input o).map (fun r => r.map (Body.elaborate o.batch.callees o.batch.withoutErr))).mapM _ = _ at done
  apply Admission.map_projection done
  intro result q hit
  cases result with
  | error _ => contradiction
  | ok b => exact (admitted o.batch hit).trans (label_elaborate b)

private def markName (ns : Set) (name : Option String) := name.elim ns ns.insert

private theorem initial (ms : MethodTable) (rs : List (Result Body)) :
    quietNames ms {} rs = ms.fixedExits ((rs.map token).foldl markName {}) := by
  unfold quietNames
  simp only [List.filter_nil,List.map_nil,Std.HashSet.ofList_nil,List.foldl_map]
  congr 2
  funext names x
  cases x <;> try rfl
  rename_i b
  cases h : b.decl.fixedExit b.code <;> simp [markName,token,label,h]

private theorem final (q : Checked) :
    q.withoutErr = q.methods.fixedExits ((q.procs.map published).foldl markName {}) := by
  unfold Checked.withoutErr
  rw [List.foldl_map]
  congr 2
  funext names x
  cases h : x.decl.fixedExit x.code <;> simp [markName,published,label,h]

theorem quiet_eq {o : Origin} (h : o.Produces p concrete excluded q) : o.batch.withoutErr = q.withoutErr := by
  have methods : q.methods = o.raw.methods := by rw [h.image,Methods.inherit_methods,ByteLiterals.intern_methods]
  change quietNames o.raw.methods {} (input o) = _
  rw [initial,final,methods,collected h]

/-- A direct call routed to one continuation during resolution has
    no ordinary refusal in the published program either. -/
theorem forwarded {o : Origin} (h : o.Produces p concrete excluded q)
    (s : Diagnostics.Sites.Path o)
    (chosen : o.scope.closed.contains s.prepared.decl.name)
    (call : s.prepared.callAt pc = some (op,.propagate)) :
    s.input.mayRefuse q.withoutErr.contains pc op = false := by
  have issued : preparedBody o.source o.calls o.raw.methods s.input = .ok (.inr s.prepared) := by
    change preparedBody o.source o.scope o.raw.methods s.input = _
    simp only [preparedBody,withOperands,s.interpreted,Bool.false_eq_true,if_false,s.dispatch,s.match_,
      s.prepare,bind,Except.bind,pure,Except.pure]
  have ok := propagated_quiet s.member issued chosen call
  change quietCall o.batch.withoutErr op at ok
  rw [quiet_eq h] at ok
  unfold quietCall at ok
  split at ok <;> try contradiction
  simp [Proc.mayRefuse,ok]

theorem quiet_names {o : Origin} (h : o.Produces p concrete excluded q) (names : (q.procs.map (·.decl.name)).Nodup)
    (methods : q.methods.Unique) : o.batch.withoutErr.contains = (Vive.Core.Typing.env q d plan).withoutErr := by
  rw [quiet_eq h]
  exact withoutErr_eq names methods

end ViveProofs.Typing.Producer
