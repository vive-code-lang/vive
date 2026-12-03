-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing
import Vive.Core.Typing.Visits
import ViveProofs.Typing.Refinement

/-! The meaning of a compiler mask can be specified using the entry and
    edge constraints of the allocated graph. A required site occurs in
    every solution. Its occupancy bit is set when some solution retains
    definite occupancy. Unwind additionally covers partitioned resources.
    These quantifiers range over arbitrary assignments satisfying the
    constraints, including assignments with different parent orderings. -/

namespace ViveProofs.Typing

open Vive.Core Vive.Core.Typing

def NeedsUnwind (g : Env) (i : Nat) (held : SlotState) : Prop :=
  (g.ty i).owns ∧ (occupied held ∨ (held matches .partitioned _ true))

theorem needsUnwind_of_weakens (h : Weakens (g.slot i) a b) (required : NeedsUnwind g i b) :
    NeedsUnwind g i a := by
  rcases h with rfl | ⟨_, rfl, _⟩ | ⟨read, _⟩
  · exact required
  · simp [NeedsUnwind, occupied] at required
  · exact ⟨required.1, .inl (reader_occupied read)⟩

/-- The most precise assignment among all solutions of the entry and
    successor constraints. Parent sets are compared by inclusion. -/
def PrincipalAssignment (g : Env) (code : Array Instr) (a : Flow.AtPC) : Prop :=
  Flow.Solution g code a ∧ ∀ b, Flow.Solution g code b → Flow.Finer g code a b

theorem PrincipalAssignment.visited (best : PrincipalAssignment g code a) (hi : pc < code.size) (active : a pc = some s) :
    ProcFlow.Visited code pc := best.1.visited best.2 hi active

theorem principal_assignment (h : Implicit p root plan n) (hq : q ∈ p.procs) (impl : body q) :
    PrincipalAssignment (env p q.decl plan) q.code (n.point q.decl.name) := by
  obtain ⟨t, found, _, best⟩ := h.principal hq impl
  have lookup : n.point q.decl.name = Flow.lookup t := by
    funext pc
    simp [Notes.point, found, Flow.lookup]
  rw [lookup]
  exact best

theorem principal_of_resolved (resolved : Resolved p root plan) (member : q ∈ p.procs) (impl : body q) :
    ∃ a, PrincipalAssignment (env p q.decl plan) q.code a := by
  obtain ⟨labels,_,typed⟩ := resolved
  have best := principal_assignment typed (q := Masks.put labels q) (List.mem_map_of_mem member) impl
  rw [Masks.same_env] at best
  exact ⟨_,best⟩

theorem signature_of_resolved (typed : Resolved p root plan) (mem : q ∈ p.procs) :
    Signature (env p q.decl plan) := by
  obtain ⟨labels,n,h⟩ := typed
  have s := (h.typed.atProc (Masks.put labels q) (List.mem_map_of_mem mem)).1.1
  rw [h.fixed,Masks.same_env] at s
  exact s

theorem local_of_resolved {pc : Nat} (resolved : Resolved p root plan) (member : q ∈ p.procs) (impl : body q)
    (principal : PrincipalAssignment (env p q.decl plan) q.code a)
    (atPC : a pc = some s) (ins : q.code[pc]? = some i) : ∃ t, Local (env p q.decl plan) t i := by
  obtain ⟨labels,n,typed⟩ := resolved
  let r := Masks.put labels q
  have hr : r ∈ (Masks.mark p labels).procs := List.mem_map_of_mem member
  have width := (Array.getElem?_eq_some_iff.mp ins).1
  have other := principal_assignment typed hr impl
  rw [Masks.same_env] at other
  obtain ⟨t,ht,_⟩ := principal.2 _ other.1 pc width _ atPC
  have proc := (typed.typed.atProc r hr).2
  simp only [show body r = true from impl,if_true] at proc
  obtain ⟨_,u,fetch,_,rule,_⟩ := proc.2.2 pc width t ht
  change q.code[pc]? = some u at fetch
  rw [ins] at fetch
  cases Option.some.inj fetch
  rw [typed.fixed,Masks.same_env] at rule
  exact ⟨t,rule⟩

theorem shape_of_resolved {pc : Nat} (resolved : Resolved p root plan) (member : q ∈ p.procs) (impl : body q)
    (principal : PrincipalAssignment (env p q.decl plan) q.code a)
    (atPC : a pc = some s) (ins : q.code[pc]? = some (.step op y n)) : Shape (env p q.decl plan) op := by
  obtain ⟨_,rule⟩ := local_of_resolved resolved member impl principal atPC ins
  cases rule with | step operands _ => exact operands.1

/-- Every solution supplies a context for this instruction. -/
def RequiredSite (g : Env) (code : Array Instr) (pc : Nat) : Prop :=
  ∀ a, Flow.Solution g code a → (a pc).isSome

/-- Some solution retains the indicated fact about this slot. This
    expresses precision of static information after joining predecessors. -/
def Attainable (g : Env) (code : Array Instr) (pc i : Nat) (fact : SlotState → Prop) : Prop :=
  ∃ a, Flow.Solution g code a ∧ ∃ s, a pc = some s ∧ ∃ held, s.frame[i]? = some held ∧ fact held

theorem required_site_iff (a : PrincipalAssignment g code atPC) (hi : pc < code.size) :
    RequiredSite g code pc ↔ (atPC pc).isSome := by
  constructor
  · exact fun h => h atPC a.1
  · intro required b hb
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp required
    obtain ⟨t, ht, _⟩ := a.2 b hb pc hi s hs
    exact Option.isSome_iff_exists.mpr ⟨t, ht⟩

/-- The principal context retains all attainable facts that survive
    refinement, including definite occupancy and cleanup obligations. -/
theorem attainable_iff (a : PrincipalAssignment g code atPC) (hi : pc < code.size) (hit : atPC pc = some s)
    (stable : ∀ {u v}, Weakens (g.slot i) u v → fact v → fact u) :
    Attainable g code pc i fact ↔ ∃ held, s.frame[i]? = some held ∧ fact held := by
  constructor
  · rintro ⟨b, hb, t, ht, held, slot, valid⟩
    obtain ⟨other, ho, weak⟩ := a.2 b hb pc hi s hit
    cases Option.some.inj (ho.symm.trans ht)
    obtain ⟨value, hv, fits⟩ := slot_of_fits weak.1 slot
    exact ⟨value, hv, stable fits valid⟩
  · exact fun valid => ⟨atPC, a.1, s, hit, valid⟩

/-- An occupancy row and the corresponding unwind list in the graph. -/
structure FaithfulRow (g : Env) (q : CheckedProc) (pc : Nat) : Prop where
  present : q.occupancy[pc]?.isSome
  distinct : (q.unwindAt pc).Nodup
  live : ∀ i < g.slots.size, q.occupiedAt pc i ↔ Attainable g q.code pc i (fun v => occupied v)
  unwind : ∀ i, i ∈ q.unwindAt pc ↔ Attainable g q.code pc i (NeedsUnwind g i)

theorem recorded_iff (a : PrincipalAssignment g q.code atPC)
    (hi : pc < q.code.size) (hit : atPC pc = some s) :
    Recorded g q pc s ↔ FaithfulRow g q pc := by
  have scope := a.1.scope pc (List.mem_range.mpr hi) s (by simp [hit])
  have live (i : Nat) := attainable_iff (i := i) (fact := fun v => occupied v) a hi hit occupied_of_weakens
  have unwind (i : Nat) := attainable_iff (i := i) (fact := NeedsUnwind g i) a hi hit needsUnwind_of_weakens
  constructor
  · intro h
    have cell (i : Nat) (bound : i < s.frame.size) :=
      h.2.2.2.2 (s.frame[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [bound]))
    refine ⟨h.1, h.2.2.1, ?_, ?_⟩
    · intro i ok
      have bound : i < s.frame.size := by rwa [scope.1]
      rw [live, (cell i bound).2.1]
      simp [bound]
    · intro i
      rw [unwind]
      by_cases bound : i < s.frame.size
      · simpa [bound, NeedsUnwind] using (cell i bound).2.2
      simp [getElem?_neg s.frame i bound, mt (h.2.2.2.1 i) bound]
  · intro row
    refine ⟨row.present, scope.1, row.distinct, ?_, ?_⟩
    · intro i member
      obtain ⟨_, slot, _⟩ := (unwind i).mp ((row.unwind i).mp member)
      exact (Array.getElem?_eq_some_iff.mp slot).1
    rintro ⟨v, i⟩ mem
    have slot : s.frame[i]? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
    have bound : i < g.slots.size := scope.1 ▸ (Array.getElem?_eq_some_iff.mp slot).1
    refine ⟨?_, ?_, ?_⟩
    · rw [scope.1]
      exact scope.2 _ (List.fst_mem_of_mem_zipIdx mem)
    · have eqv := (row.live i bound).trans (live i)
      simpa [slot] using eqv
    · simpa [NeedsUnwind, slot] using (row.unwind i).trans (unwind i)

/-- The stored masks reflect the declaration and successor constraints
    at every site that those constraints force. Each body is considered
    from its own entry, including private procedures. -/
def MaskFidelity (p : Checked) (plan : CallFrame.Plan) : Prop :=
  ∀ q ∈ p.procs, body q → ∀ pc < q.code.size,
    RequiredSite (env p q.decl plan) q.code pc → FaithfulRow (env p q.decl plan) q pc

/-- Exact decision for the production masks. The first conjunct asks
    whether any masks admit the allocated instructions. The second tests
    the actual rows against independent entry and edge constraints. -/
theorem certifyWith_iff_faithful :
    (certifyWith p root plan).isOk ↔ Resolved p root plan ∧ MaskFidelity p plan := by
  rw [certifyWith_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨⟨_, _, h.rebuild⟩, ?_⟩
    intro q hq impl pc hi required
    have best := principal_assignment h hq impl
    obtain ⟨s, hit⟩ := Option.isSome_iff_exists.mp ((required_site_iff best hi).mp required)
    have sites := (h.typed.atProc q hq).2
    rw [if_pos impl, h.fixed] at sites
    exact (recorded_iff best hi hit).mp (sites.2.2 _ hi _ hit).1
  · rintro ⟨⟨labels, n, h⟩, faithful⟩
    refine ⟨n, h.nominals, h.fixed, Masks.contexts.mp h.contexts, Masks.unmark h.typed ?_⟩
    intro q hq impl pc hi s hit _
    have marked := principal_assignment h (q := Masks.put labels q) (List.mem_map_of_mem hq) impl
    rw [Masks.same_env] at marked
    have best : PrincipalAssignment (env p q.decl plan) q.code (n.point q.decl.name) := marked
    rw [h.fixed]
    exact (recorded_iff best hi hit).mpr (faithful _ hq impl _ hi ((required_site_iff best hi).mpr (by simp [hit])))

/-- Specialization to the call-preservation plan computed for the graph. -/
theorem certify_iff_faithful :
    (certify p root).isOk ↔ Resolved p root (CallFrame.infer p) ∧ MaskFidelity p (CallFrame.infer p) :=
  certifyWith_iff_faithful

end ViveProofs.Typing
