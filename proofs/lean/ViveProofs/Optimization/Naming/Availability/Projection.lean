-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Solver

/-! Every changed physical operand in an admitted instruction has a live reaching definition. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
open ViveProofs.Typing.Producer
open Allocated (Ready ticket)
open ViveProofs.Typing.Vacancies (PrincipalFacts)

def Entries (graph : SSA.Graph) (pc : Nat) (state : Nat → Bool) :=
  ∀ key i, (key,i) ∈ ((graph.sites[pc]?.map (·.homes)).getD []) → state i = true

theorem Entries.lands (h : Entries graph pc (mark f)) (pick : SSA.Selects key ((graph.sites[pc]?.map (·.homes)).getD []) r) :
    Ready f r := by
  intro i
  rcases pick i with same | lookup
  · exact .inl same
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
  right
  apply (present _).mp
  apply h (key i)
  rw [eq]
  exact List.mem_append_right a List.mem_cons_self

private theorem same_ticket (r : ReadMap) (op : Vive.Core.Op) (h : ticket (r.operation op)) :
    (⟨id,id⟩ : ReadMap).operation op = r.operation op := by
  cases op <;> first | rfl | contradiction | skip
  case destination d | object d | bank d | protocol d | host d => cases d <;> first | rfl | contradiction

variable {q : CheckedProc} {c : Check.Flow.Config} {t : Check.Flow.Arrivals} {p : Checked} {plan : CallFrame.Plan}
variable {facts : Facts} {pc : Nat} {op : Vive.Core.Op}
variable (made : Issued q c t) (links : Links p q c) (best : PrincipalFacts (env p q.decl plan) q.code facts)
variable (ok : FormedBody p q plan)

include made links best ok in
/-- Every physical home considered by SSA at a visited instruction is occupied.
    It either belongs to a raw input, or bears the same interpreted name as one. -/
theorem entries (here : t pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    Entries q.graph pc (mark (retire (env p q.decl plan) row.live op)) := by
  have pos : 0 < c.code.size := made.graph.size ▸ links.graph.entry
  obtain ⟨active,reads,_⟩ := inspected made links best ok here fetch
  rw [made.built]
  intro key i mem
  obtain ⟨j,read,eq⟩ := Dynamic.source_value q.decl c.code (signaturesOf c) (fun _ => []) pos active.cache mem
  rw [←eq]
  exact reads _ read

include made links best ok in
/-- Each home in the emitted table agrees with the stored occupancy mask. -/
theorem recorded (here : t pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    Entries q.graph pc (q.occupiedAt pc) := by
  have held := entries made links best ok here fetch
  rw [((holds made links best ok here).windows.retire op).2] at held
  intro key i mem
  rw [(made.masks (Array.getElem?_eq_some_iff.mp fetch).1 here).occupied]
  exact held key i mem

include made links best ok in
/-- At every actual source inspection both physical remaps are typed and ready. -/
theorem projection (here : t pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    let g := env p q.decl plan
    let f := retire g row.live op
    ∃ (raw : Vive.Core.Op) (r : ReadMap), c.code[pc]? = some (.step raw y n) ∧ r.operation raw = op ∧
      r.Typed g.slots ∧ Ready f r.slot ∧ Ready f r.word ∧ (ticket op → r.slot = id) := by
  obtain ⟨r,choose,eq⟩ := made.selected pc
  obtain ⟨raw,src,matched⟩ := ReadMap.original eq fetch
  by_cases guarded : ticket op
  · exact ⟨raw,⟨id,id⟩,src,(same_ticket r raw (matched ▸ guarded)).trans matched.symm,ReadMap.Typed.identity _,
      fun _ => .inl rfl,fun _ => .inl rfl,fun _ => rfl⟩
  have occupied_ := entries made links best ok here fetch
  exact ⟨raw,r,src,matched.symm,choose.typed,occupied_.lands choose.slots,occupied_.lands choose.words,fun h => (guarded h).elim⟩

end ViveProofs.Optimization.Naming.Availability
