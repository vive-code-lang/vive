-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Faults
import Vive.Core.Typing.Consequences

namespace Vive.Core.Typing

/-- Discover obligations only at reachable sites, propagating possible
    faults to named callers and alias restrictions to forwarded inputs. -/
def contracts (p : Checked) (plan : CallFrame.Plan) (frames : Frames) : Except Failure Notes := do
  let faulty ← Faults.collect p {plan,frames}
  Contracts.collect p {plan,frames,faulty}

/-- Every contract walk terminates, independently of whether the
    operand, protocol or structural permission checks will succeed. -/
theorem contracts_terminate (ok : Nominals.Admitted p.records) (plan : CallFrame.Plan) (frames : Frames) :
    ∃ n, contracts p plan frames = .ok n := by
  obtain ⟨faulty,direct⟩ := Faults.terminates p {plan,frames}
  obtain ⟨n,closed⟩ := Contracts.terminates ok {plan,frames,faulty}
  exact ⟨n,by rw [contracts,direct]; exact closed⟩

def certifyWith (p : Checked) (root : String) (plan : CallFrame.Plan) :=
  if Nominals.admits p.records then checked (inferWith p root plan (contracts p plan))
  else .error ⟨root,none,"growing recursive type argument"⟩

/-- All finite annotations except the preservation plan are existential.
    Frame contexts are justified by least extensions from the actual entries. -/
structure Implicit (p : Checked) (root : String) (plan : CallFrame.Plan) (n : Notes) : Prop where
  nominals : Nominals.Admitted p.records
  fixed : n.plan = plan
  contexts : Contexts p plan p.procs n.frames
  typed : WellTyped p root n

theorem certifyWith_sound (ok : certifyWith p root plan = .ok proof) : Implicit p root plan proof.val := by
  unfold certifyWith at ok
  split at ok
  · rename_i decls
    obtain ⟨derived,⟨_,_,supplied⟩,typed⟩ := checked_sound _ ok
    exact ⟨Nominals.admits_iff.mp decls,congrArg Notes.plan supplied,derived,typed⟩
  · contradiction

theorem certifyWith_iff : (certifyWith p root plan).isOk ↔ ∃ n, Implicit p root plan n := by
  constructor
  · intro ok
    cases result : certifyWith p root plan with
    | error why => rw [result] at ok; contradiction
    | ok proof => exact ⟨proof.val,certifyWith_sound result⟩
  · rintro ⟨n,growth,rfl,derived,typed⟩
    rw [certifyWith,if_pos (Nominals.admits_iff.mpr growth),checked_iff]
    obtain ⟨faulty,direct,covered⟩ := Faults.complete typed
    obtain ⟨permissions,shared,closed,valid⟩ := Contracts.complete covered
    let out := {n with faulty,permissions,shared}
    refine ⟨out,derived,⟨{out with grants := {}},?_,rfl⟩,valid⟩
    change contracts p n.plan n.frames = _
    rw [contracts,direct]
    exact closed

instance : Decidable (∃ n, Implicit p root plan n) := decidable_of_iff _ certifyWith_iff

def certify (p : Checked) (root : String) : Except Failure { notes // WellTyped p root notes } :=
  certifyWith p root (CallFrame.infer p)

theorem certify_iff : (certify p root).isOk ↔ ∃ n, Implicit p root (CallFrame.infer p) n :=
  certifyWith_iff

theorem Implicit.principal (h : Implicit p root plan notes) (member : q ∈ p.procs) (impl : body q) :
    let g := env p q.decl plan
    ∃ t, notes.frames[q.decl.name]? = some t ∧ Flow.Inferred g q.code t ∧ Flow.Principal g q.code t := by
  obtain ⟨t,atPC,path⟩ := h.contexts.procedure h.typed.procedures member impl
  have fits := Flow.explicit h.typed member impl
  have table : notes.point q.decl.name = Flow.lookup t := by
    funext pc
    simp [Notes.point,atPC,Flow.lookup]
  rw [table,h.fixed] at fits
  exact ⟨t,atPC,path,Flow.principal path fits.scope⟩

private theorem Implicit.subsites (h : Implicit p root plan n) (typed : WellTyped p root m)
    (same : m.plan = plan) : Contracts.ActiveWithin p n m := by
  intro q mem pc hi on
  by_cases impl : body q
  · obtain ⟨t,atPC,_,_,least⟩ := h.principal mem impl
    have model := Flow.explicit typed mem impl
    rw [same] at model
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp on
    have mark : Flow.lookup t pc = some s := by simpa [Notes.point,atPC,Flow.lookup] using hs
    obtain ⟨v,hit,_⟩ := least _ model pc hi s mark
    exact Option.isSome_iff_exists.mpr ⟨v,hit⟩
  have empty := (typed.atProc q mem).2
  rw [if_neg impl] at empty
  simp [Array.isEmpty] at empty
  simp [empty] at hi

/-- Every valid typing at this plan includes the effects, structural
    permissions and shared-input restrictions in the returned certificate. -/
theorem certified_minimal (ok : certifyWith p root plan = .ok proof)
    (typed : WellTyped p root m) (same : m.plan = plan) :
    (∀ x ∈ proof.val.faulty, x ∈ m.faulty) ∧
    (∀ x ∈ proof.val.permissions, x ∈ m.permissions) ∧
    (∀ x ∈ proof.val.shared, x ∈ m.shared) := by
  have h := certifyWith_sound ok
  have on := h.subsites typed same
  simp only [certifyWith,Nominals.admits_iff.mpr h.nominals,if_true] at ok
  obtain ⟨data,run,eq⟩ := (checked_sound _ ok).supplied
  let n : Notes := {plan,frames := proof.val.frames}
  unfold contracts at run
  cases done : Faults.collect p n with
  | error => rw [done] at run; contradiction
  | ok faults =>
    rw [done] at run
    obtain ⟨little,needs⟩ := Faults.minimal (n := n) typed on same.symm done
    obtain ⟨kept,uses,shared⟩ := Contracts.least (n := {n with faulty := faults}) typed on same.symm needs run
    rw [eq]
    exact ⟨kept ▸ little,uses,shared⟩

/-- Any explicit solution must agree on the exact grants assigned by the
    reader, including repeated entries to a worker or a loop. -/
theorem certified_grants (ok : certifyWith p root plan = .ok proof) (typed : WellTyped p root m)
    (same : m.plan = plan) (mem : q ∈ p.procs) (pc : Nat) (grant : Standard.Ctx)
    (hit : (proof.val.grants.getD q.decl.name {})[pc]? = some grant) :
    (m.grants.getD q.decl.name {})[pc]? = some grant := by
  have sub := (certified_minimal ok typed same).1
  have growth := (certifyWith_sound ok).nominals
  simp only [certifyWith,Nominals.admits_iff.mpr growth,if_true] at ok
  rw [checked_grants ok] at hit
  exact Authority.minimal typed.procedures mem
    (fun h => Faults.narrower_grants sub (typed.grants h q mem)) pc grant hit

/-- The actual reader's table, including both ordinary exits of every
    recursive call, is a fixed point with a finite derivation. -/
theorem certified_procedure (ok : certify p root = .ok proof) (member : q ∈ p.procs) (impl : body q) :
    let g := env p q.decl proof.val.plan
    ∃ t, proof.val.frames[q.decl.name]? = some t ∧ Flow.Inferred g q.code t ∧
      Flow.Principal g q.code t := by
  have h := certifyWith_sound ok
  rw [h.fixed]
  exact h.principal member impl

/-- Once a body is entered, its inferred table contains exactly the
    sites reached under the checked successor rules. A disconnected
    cycle cannot justify phantom effects by referring to itself. -/
theorem certified_sites (ok : certify p root = .ok proof) (entered : Reached p root proof.val q 0) :
    proof.val.active q.decl.name pc ↔ Reached p root proof.val q pc := by
  obtain ⟨mem,impl,_⟩ := reachable_typed proof.property entered
  constructor
  · intro active
    obtain ⟨t,hit,path,sol,least⟩ := certified_procedure ok mem impl
    have atSite : proof.val.point q.decl.name = Flow.lookup t := by
      funext i
      simp [Notes.point,hit,Flow.lookup]
    have shape := ((Domain.arrays_iff _).mp path.closed.1).1
    have size : t.size = q.code.size := by simpa [Flow.start] using shape.symm
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp active
    rw [atSite] at hs
    have bound : pc < q.code.size := by
      apply Decidable.byContradiction; intro bad
      simp [Flow.lookup,getElem?_neg t pc (by omega)] at hs
    classical
    let keep := fun i => if Reached p root proof.val q i then Flow.lookup t i else none
    have valid : Flow.Solution (env p q.decl proof.val.plan) q.code keep := by
      refine ⟨?_,?_,?_⟩
      · intro k hk x hx
        unfold keep at hx
        split at hx
        · exact sol.scope k hk x hx
        · contradiction
      · intro nonempty
        simpa [Flow.Accepts,keep,entered] using sol.entry nonempty
      intro i x ins mark fetch k out edge
      unfold keep at mark
      split at mark
      · rename_i here
        have toK : Reached p root proof.val q k := here.next fetch (by simpa [atSite,mark] using edge)
        simpa [Flow.Accepts,keep,toK] using sol.next i x ins mark fetch k out edge
      · contradiction
    obtain ⟨_,live,_⟩ := least _ valid pc bound s hs
    unfold keep at live
    split at live <;> first | assumption | contradiction
  · intro visit
    obtain ⟨_,_,_,s,present,_⟩ := reachable_typed proof.property visit
    exact Option.isSome_iff_exists.mpr ⟨s,present⟩

end Vive.Core.Typing
