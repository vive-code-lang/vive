-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Contract

/-! A closed admission batch preserves the sequence of callable
    contracts, including internal names assigned by lexical binding. -/
namespace Vive.Core.Admission

open Result

theorem map_projection {xs : List α} {ys : List β} {make : α → δ} {f : δ → Result β} {a : α → γ} {b : β → γ}
    (run : (xs.map make).mapM f = .ok ys) (agree : ∀ x y, f (make x) = .ok y → b y = a x) : ys.map b = xs.map a := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj run; rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons] at run
    obtain ⟨y,one,run⟩ := bind_ok run
    obtain ⟨ys,tail,done⟩ := bind_ok run
    cases Except.ok.inj done
    simp only [List.map_cons,agree x y one,ih tail]

theorem batch_contracts (p : Program) (locals : List Proc)
    (done : let b := prepareBodies p locals scope methods imports
      b.resolved.mapM (b.inspect excluded) = .ok procs) :
    procs.map (fun q => contract q.decl) = locals.map (declaredContract p.records) := by
  let batch := prepareBodies p locals scope methods imports
  let calls := localCalls p locals scope methods imports
  let process := fun (d : Proc) => (resolveBody p calls methods d).map (Body.elaborate batch.callees batch.withoutErr)
  have inputs : batch.resolved = locals.map process := by
    simp only [batch,process,prepareBodies,resolveBodies,calls,List.map_map,Function.comp_def]
  change batch.resolved.mapM _ = _ at done
  rw [inputs] at done
  apply map_projection done
  intro d q checked
  cases eq : resolveBody p calls methods d with
  | error e => simp [process,eq,Bodies.inspect,bind,Except.bind,Except.map] at checked
  | ok b =>
    change batch.inspect excluded (process d) = .ok q at checked
    simp only [process,eq] at checked
    have same := (Bodies.inspection checked).1
    rw [same]
    exact b.elaborate_contract.trans (resolveBody_contract eq)

theorem final_contracts (raw : Checked) :
    (Methods.inheritPromises (ByteLiterals.intern raw)).procs.map (fun q => contract q.decl) =
      raw.procs.map (fun q => contract q.decl) := by
  have same := (inherit_undecorated (ByteLiterals.intern raw)).trans (intern_undecorated raw)
  have projected := congrArg (List.map fun q : CheckedProc => contract q.decl) same
  simp only [List.map_map] at projected
  exact projected

theorem Origin.Produces.contracts {o : Origin} (accepted : o.Produces p concrete excluded checked) :
    checked.procs.map (fun q => Admission.contract q.decl) = o.source.procs.map (declaredContract p.records) := by
  rw [accepted.image,final_contracts,← accepted.records]
  exact batch_contracts _ _ accepted.bodies

private theorem contract_names {procs : List CheckedProc} {locals : List Proc}
    (same : procs.map (fun q => contract q.decl) = locals.map (declaredContract records)) :
    procs.map (·.decl.name) = locals.map Proc.name := by
  have name (d) : (declaredContract records d).name = d.name := by unfold declaredContract; split <;> rfl
  have projected := congrArg (List.map Proc.name) same
  simpa only [List.map_map,Function.comp_def,contract,name] using projected

theorem Origin.Produces.names {o : Origin} (accepted : o.Produces p concrete excluded checked) :
    checked.procs.map (·.decl.name) = o.source.procs.map Proc.name :=
  contract_names accepted.contracts

theorem prepared_contracts (done : prepareBindings p concrete {} none excluded = .ok unit) :
    unit.checked.procs.map (fun q => contract q.decl) = unit.sources.map (declaredContract p.records) := by
  obtain ⟨source,locals,scope,procs,methods,_,_,same,src,headers,_,run,image⟩ := prepared_batch done
  have work : let b := prepareBodies source locals scope methods {}
      b.resolved.mapM (b.inspect excluded) = .ok procs := by
    obtain ⟨_,ok,out⟩ := bind_ok run
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj out)
    exact ok
  rw [image,final_contracts,← same,← src,headers]
  simpa using batch_contracts source locals work

theorem prepared_names (done : prepareBindings p concrete {} none excluded = .ok unit) :
    unit.checked.procs.map (·.decl.name) = unit.sources.map Proc.name :=
  contract_names (prepared_contracts done)

end Vive.Core.Admission
