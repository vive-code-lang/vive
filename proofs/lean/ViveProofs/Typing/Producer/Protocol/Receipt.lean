-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Permissions
import ViveProofs.Typing.Producer.Protocol.Reach
import Vive.Core.CallEffects.Paths

/-! Transferring a grant assignment to the exact fault set of a pruned graph. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Capabilities
open Typing (Protocols)
open KeyLower (Rescoped)

private def Restrictions (r : CallRestrictions) (q : CheckedProc) :=
  q.decl.name ∉ r.blocked → q.violation? .noFault r.nativeTypes = .ok none ∧
    ∃ sites, q.callSites = .ok sites ∧ ∀ c ∈ sites, c.1 ∉ r.blocked

private theorem rescope (h : Rescoped a b) (ok : Restrictions r a) : Restrictions r b := by
  induction h <;> assumption

private theorem project {r : CallRestrictions} (map_ : Projection raw p) (closed : r.Closed .noFault raw.procs) : r.Closed .noFault p.procs := by
  intro q mem
  obtain ⟨_,got,copy⟩ := map_ q mem
  exact rescope copy (closed _ (findDecl?_member got).1)

def Granted (p : Checked) (faults : Typing.Faults.Set) := ∀ q ∈ p.procs, ∃ held, Protocols p q held faults

/-- The grant solver’s fault names are exactly the names that admit a
    feasible chain to a violation or an unbound implementation. -/
theorem named {p : Checked} (run : p.faultingProcs = .ok names) :
    x ∈ Std.HashSet.ofList names ↔ CallPolicy.Excludes .noFault p x := by
  rw [Checked.faultingProcs_eq] at run
  obtain ⟨r,issued,hit⟩ := Result.bind_ok run
  rw [←Except.ok.inj hit,←(Checked.restrictions_closed issued).1]
  exact Checked.restrictions_exact issued

theorem names {p : Checked} (ready : ∀ q ∈ p.procs, q.callSites.isOk) :
    ∃ ns, p.faultingProcs = .ok ns := by
  obtain ⟨r,issued⟩ := (Checked.callRestrictions_iff p .noFault).mpr ready
  exact ⟨r.names,by rw [Checked.faultingProcs_eq,issued]; rfl⟩

theorem subset {p g : Checked} (map_ : Projection p g) (table : g.methods = p.methods)
    (old : p.faultingProcs = .ok parents) (new_ : g.faultingProcs = .ok chosen) :
    ∀ x ∈ Std.HashSet.ofList chosen, x ∈ Std.HashSet.ofList parents := by
  rw [Checked.faultingProcs_eq] at old
  obtain ⟨r,issued,hit⟩ := Result.bind_ok old
  obtain ⟨close,methods⟩ := Checked.restrictions_linked issued
  rw [←Except.ok.inj hit,←(Checked.restrictions_closed issued).1]
  have storage : CallPolicy.native .noFault g = .ok r.nativeTypes := (Checked.restrictions_graph issued).2.1
  exact fun _ fault => (project map_ close).blocked (table.symm ▸ methods) storage ((named new_).mp fault)

def Receipt (p : Checked) := ∃ ns, p.faultingProcs = .ok ns ∧ Granted p (.ofList ns)

theorem Receipt.exact (h : Receipt p) : ∃ ns, p.faultingProcs = .ok ns ∧
    (∀ k, k ∈ Std.HashSet.ofList ns ↔ CallPolicy.Excludes .noFault p k) ∧ Granted p (.ofList ns) := by
  obtain ⟨ns,run,ok⟩ := h
  exact ⟨ns,run,fun _ => named run,ok⟩

theorem Granted.narrow (h : Granted p f) (small : ∀ x ∈ f', x ∈ f) : Granted p f' := by
  intro q mem
  obtain ⟨held,all⟩ := h q mem
  exact ⟨held,Typing.Faults.narrower_grants small all⟩

theorem Receipt.active (r : Receipt p) (read_ : Typing.Faults.collect p n = .ok f)
    (vis : Requirements.Visits p n) (cb : Requirements.Callbacks p) (ex : Requirements.VisibleFaults p n) :
    Granted p f := by
  obtain ⟨ns,run,ok⟩ := r
  exact ok.narrow ((Typing.Faults.collected read_).2 _ (Requirements.named_policy run vis cb ex))

theorem Receipt.potential (r : Receipt p) (vis : ∀ q ∈ p.procs, visible q) :
    Granted p (Typing.Faults.potential p) := by
  obtain ⟨ns,run,ok⟩ := r
  exact ok.narrow (covers_faults run vis)

/-- In an unscheduled base each retained worker obtains empty
    grants from its approved control edges. -/
def Funding (base p : Checked) :=
  ∀ q ∈ p.procs, ∃ a, base.findProc? q.decl.name = some a ∧ KeyLower.Rescoped a q ∧
    (scheduled base = false → Valid base a)

theorem Funding.projection (workers : Funding base p) : Projection base p := by
  intro q mem
  obtain ⟨a,hit,copy,_⟩ := workers q mem
  exact ⟨a,hit,copy⟩

theorem Funding.receipt (workers : Funding base p) (accepted : Capabilities.check base = .ok ())
    (table : p.methods = base.methods) (known : ∀ q ∈ p.procs, q.callSites.isOk)
    (links : ∀ q ∈ p.procs, LiveCalls p q) : Receipt p := by
  obtain ⟨ns,run⟩ := names known
  have map_ := workers.projection
  refine ⟨ns,run,fun q mem => ?_⟩
  obtain ⟨a,hit,copy,valid⟩ := workers q mem
  have m := (findDecl?_member hit).1
  by_cases on : scheduled base = true
  · obtain ⟨_,proof_⟩ := solved accepted on
    obtain ⟨_,_,grants,_⟩ := proof_.grants m
    exact transport map_ copy (Typing.Faults.narrower_grants (subset map_ table proof_.names run) grants) (links q mem)
  have off := Bool.eq_false_iff.mpr on
  obtain ⟨_,ok⟩ := (valid off).protocols (faults:=Std.HashSet.ofList ns) off m
  exact transport map_ copy ok (links q mem)

end ViveProofs.Typing.Producer.Protocol
