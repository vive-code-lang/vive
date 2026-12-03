-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Allocated
import ViveProofs.Typing.Producer.Places

/-! At each read the source checks apply to the same home, or
    the allocated home has a live reaching definition. A slot used
    as a value must also be clear of any exclusive loan. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow (inspectedRole Inspection)
open Residence (unlocked Unlocked)
open Allocated (ticket Ready)

def movable (code : Array Instr) (pc : Nat) := match code[pc]? with
  | some (.step op ..) => !ticket op
  | _ => false

def readableSlot (t : Residence.Table) (code : Array Instr) (pc i : Nat) :=
  movable code pc && t.defined pc i && t.free pc i

def writable (t : Residence.Table) (code : Array Instr) (pc : Nat) :=
  match code[pc]? with
  | some (.step op ..) => (Allocated.mutable op).all (t.available pc)
  | _ => true

def Placed (g : Env) (q : CheckedProc) (t : Residence.Table) :=
  Placement g t q.code ∧
    ∀ pc ∈ List.range q.code.size, SSA.allows q.graph pc (readableSlot t q.code pc) (t.defined pc) ∧ writable t q.code pc

instance : Decidable (Placed g q t) := by unfold Placed; infer_instance

def Homes (g : Env) (q : CheckedProc) := Placed g q (Residence.predicates g q.code)

instance : Decidable (Homes g q) :=
  decidable_of_iff (Placed g q (Residence.prepare g q.code)) (by rw [Residence.prepare_eq]; rfl)

def unheldInputs (t : Residence.Table) (code : Array Instr) (pc : Nat) :=
  match code[pc]? with
  | some (.step op ..) => (operands op).1.all fun a => !inspectedRole a.1 || t.free pc a.2
  | _ => true

def Unheld (t : Residence.Table) (code : Array Instr) := ∀ pc ∈ List.range code.size, unheldInputs t code pc

instance : Decidable (Unheld t code) := by unfold Unheld; infer_instance

/-- When the compiler elides the mutable loan index, reaching
    definitions can establish that the tested inputs are unheld. -/
def Tracking (g : Env) (code : Array Instr) :=
  WindowIndex g ∨ Unheld (Residence.predicates g code) code

instance : Decidable (Tracking g code) :=
  decidable_of_iff (WindowIndex g ∨ Unheld (Residence.prepare g code) code) (by rw [Residence.prepare_eq]; rfl)

private theorem separate (ok : ExclusiveReads g f op) (r : ReadMap)
    (lands : ∀ i, r.slot i = i ∨ Unlocked g f (r.slot i)) : ExclusiveReads g f (r.operation op) := by
  rcases ok with restore | holds
  · exact .inl ((Allocated.restore op r).trans restore)
  right
  intro h mem exclusive a arg role
  rw [Allocated.slots] at arg
  obtain ⟨⟨k,i⟩,source,rfl⟩ := List.mem_map.mp arg
  have no := holds h mem exclusive (k,i) source role
  cases k <;> try exact no
  rcases lands i with eq | free
  · simpa [ReadMap.operand,eq] using no
  exact free h mem exclusive

private theorem ending_exclusive (yes : ending op) : ExclusiveReads g f op := by
  right
  intro h mem exclusive pair arg needed
  unfold ending at yes
  split at yes <;> try contradiction
  all_goals
    simp [Typing.Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,
      Typing.Traversal.recordSlot_run,Typing.Traversal.slots_run] at arg
    first | cases arg; contradiction | obtain ⟨_,_,rfl⟩ := arg; contradiction

structure Remapping (c : Check.Flow.Config) (g : Env) (pc : Nat) (f : Frame) (op : Op) (raw : Op) (r : ReadMap) : Prop where
  selected : r.operation raw = op
  slots : Ready f r.slot
  words : Ready f r.word
  output : Allocated.Unclaimed f raw
  tickets : ticket op → r.slot = id
  separates : Inspection c pc f raw → Separates g f op

theorem Homes.projection (homes : Homes (env p q.decl plan) q) (ok : FormedBody p q plan)
    (tracking : Tracking (env p q.decl plan) q.code)
    (made : Issued q c t) (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    ∃ raw r, c.code[pc]? = some (.step raw y n) ∧ Remapping c (env p q.decl plan) pc (retire (env p q.decl plan) row.live op) op raw r := by
  let g := env p q.decl plan
  have formed := (ok.closed made links facts).1 pc row active
  have window := ok.ready formed fetch
  have bound := List.mem_range.mpr formed.bound
  obtain ⟨raw,r,found,slots,words,eq⟩ := made.projection (homes.2 pc bound).1 fetch
  have live (i) (test : Residence.live g q.code pc i) : Check.Flow.AccessFacts.Present (retire g row.live op) i true := by
    unfold Check.Flow.AccessFacts.Present
    rw [window.live (Residence.resident ok made links facts active test)]; rfl
  have free (i) (test : unlocked g q.code pc i) := Residence.unheld ok made links facts active test
  have homes_ (i) : r.slot i = i ∨ (!ticket op ∧ Residence.live g q.code pc (r.slot i) ∧ unlocked g q.code pc (r.slot i)) := by
    simpa only [readableSlot,movable,fetch,Bool.and_eq_true,and_assoc] using slots i
  refine ⟨raw,r,found,eq,fun i => (homes_ i).imp_right (fun h => live _ h.2.1),fun i => (words i).imp_right (live _),?_,?_,?_⟩
  · intro i pop
    have saw := (homes.2 pc bound).2
    simp only [writable,fetch,←eq,Allocated.mutable_eq,pop,Option.all_some] at saw
    exact window.free formed.legal (Residence.available ok made links facts active saw)
  · intro fixed
    funext i
    exact (homes_ i).resolve_right (fun h => by simp [fixed] at h)
  intro src
  refine ⟨?_,window.separate formed.legal (Placement.separate ok made links homes.1 facts active fetch)⟩
  by_cases end_ : ending op
  · exact ending_exclusive end_
  have same : Stationary q.decl op := .inl (Bool.eq_false_iff.mpr end_)
  rw [same.retired] at src ⊢
  rcases tracking with enabled | all
  · rw [←eq]
    exact separate (made.exclusiveReads enabled formed.width src) r (fun i => (homes_ i).imp_right (fun h => free _ h.2.2))
  right
  intro h mem unique a arg needed
  have checked := all pc bound
  simp only [unheldInputs,fetch,List.all_eq_true] at checked
  have test := checked a arg
  have yes : inspectedRole a.1 := needed
  simp only [yes,Bool.not_true,Bool.false_or] at test
  exact free _ test h mem unique

end ViveProofs.Typing.Producer
