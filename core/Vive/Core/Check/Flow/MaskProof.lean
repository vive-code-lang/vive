-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Invariant
import Vive.Core.Check.Flow.Reach
import Vive.Core.Check.Flow.Owners

/-! Source control flow determines which mask rows are populated. At a
    populated row, occupancy and exceptional cleanup are exact for the
    latest expansion. The proof includes sparse memoization, loop
    backedges, refusal preflight and promotion of returning windows. -/
namespace Vive.Core.Check.Flow

abbrev config (p : Program) (d : Proc) (code : Array Instr)
    (quiet : Std.HashSet String) (plan : CallFrame.Plan) := setup p d code d.slots.toArray quiet plan false

def disposal (d : Proc) (frame : Live) :=
  (ownerOrder d d.slots.toArray).filter fun i => bit true frame[i]!

theorem disposal_distinct (d : Proc) (v : Live) : (disposal d v).Nodup :=
  List.filter_sublist.nodup (ownerOrder_distinct _ _)

theorem disposal_mem (d : Proc) (v : Live) : i ∈ disposal d v ↔
    ∃ s, d.slots[i]? = some s ∧ s.ty.owns ∧ (Typing.occupied v[i]! ∨ (v[i]! matches .partitioned _ true)) := by
  simp [disposal,ownerOrder_mem,resource]
  constructor
  · rintro ⟨⟨slot,h,owns⟩,bit_⟩; exact ⟨slot,h,owns,bit_⟩
  · rintro ⟨slot,h,owns,bit_⟩; exact ⟨⟨slot,h,owns⟩,bit_⟩

structure Marks (d : Proc) (out : Report) (pc : Nat) (frame : Live) : Prop where
  occupied : ∃ bits, out.2.1[pc]? = some bits ∧ Agrees false bits frame
  cleanup : out.1.at? pc = some (disposal d frame)

def Blank (out : Report) (pc : Nat) := out.2.1[pc]? = some (.narrow 0) ∧ out.1.at? pc = some []

private theorem blank (pc : Nat) (absent_ : rows[pc]? = some none) : Blank (report d rows) pc := by
  unfold Blank
  simp only [report,Cleanup.at?_masks]
  split <;> simp [absent_]

private theorem marks {d : Proc} {v : Payload}
    (present : rows[pc]? = some (some (summarize (config p d code quiet plan)
      (capture d.args.length code (conditions d)) pc v)))
    (carries : Carries (config p d code quiet plan) v) : Marks d (report d rows) pc v.live := by
  let c := config p d code quiet plan
  let event := summarize c (capture d.args.length code (conditions d)) pc v
  have bits : event.occupied = v.occupancy ∧ event.cleanup = v.cleanup := promote_bits c code[pc]! v
  have mask := report_mask (d := d) present
  have unwind := report_cleanup (d := d) present
  rw [bits.1] at mask unwind
  rw [bits.2] at unwind
  refine ⟨⟨v.occupancy,mask,carries.occupied⟩,?_⟩
  rw [unwind]
  unfold disposal
  have full : (if d.slots.toArray.any (·.placeHome.isSome) then v.cleanup else v.occupancy).contains =
      fun i => bit true v.live[i]! := by
    funext i
    split
    · exact carries.cleanup i
    rename_i no
    have places : c.places.isSome = false := by
      change (Places.ofSlots d.slots.toArray).isSome = false
      rw [Places.ofSlots_isSome]
      exact Bool.eq_false_iff.mpr no
    exact carries.shape.placed.cleanup (setup_layout _) places carries.occupied i
  rw [full]

abbrev summary (c : Config) := capture c.scope.decl.args.length c.code (conditions c.scope.decl)

def Configured (c : Config) : Prop := ∃ p d code quiet plan, c = config p d code quiet plan

/-- The input table and report come from one actual worklist run. -/
structure Trace (c : Config) (out : Report) (inputs : Arrivals) : Prop where
  configured : Configured c
  run : ∃ live rows history, c.slots.mapM (entrySlot c.scope.decl) = .ok live ∧
    Analysis.Worklist.Run (visit c (summary c)) [initial c live] (empty c.code.size) history (.ok rows) ∧
    inputs = latest c history ∧ out = report c.scope.decl rows.2

theorem Trace.establishes (trace : Trace c out inputs) (inv : IssueInvariant c valid)
    (start : ∀ s, c.slots.mapM (entrySlot c.scope.decl) = .ok s → valid 0 s)
    (at_ : inputs pc = some v) : valid pc v.live := by
  obtain ⟨s,rows,history,hit,run,rfl,_⟩ := trace.run
  have ready : valid 0 (initial c s).2.live := start s hit
  obtain ⟨_,d,_,_,_,rfl⟩ := trace.configured
  exact (confirmedWith inv ready (setup_layout d) (initial_carries d hit) run at_).2

/-- The witness table stores the latest input, before retiring any
    outgoing window. Membership is exactly feasible graph reachability. -/
structure Recorded (c : Config) (out : Report) (inputs : Arrivals) : Prop where
  trace : Trace c out inputs
  size : out.2.1.size = c.code.size
  active : ∀ pc, (inputs pc).isSome ↔ Reaches c pc
  checked : ∀ pc v, inputs pc = some v → Confirmed c pc v
  marks : ∀ pc < c.code.size, ∀ v, inputs pc = some v → Marks c.scope.decl out pc v.live
  blank : ∀ pc < c.code.size, inputs pc = none → Blank out pc

theorem recorded_run (d : Proc)
    (entry : d.slots.toArray.mapM (entrySlot d) = .ok live)
    (run : Analysis.Worklist.Run (visit (config p d code quiet plan) (capture d.args.length code (conditions d)))
      [initial (config p d code quiet plan) live] (empty code.size) history (.ok rows)) :
    let c := config p d code quiet plan
    Recorded c (report d rows.2) (latest c history) := by
  let c := config p d code quiet plan
  have observations := observes run
  have validated (pc v) (hit : latest c history pc = some v) :=
    confirmed (setup_layout d) (initial_carries d entry) run hit
  have trace : Trace c (report d rows.2) (latest c history) :=
    ⟨⟨_,_,_,_,_,rfl⟩,live,rows,history,entry,run,rfl,rfl⟩
  refine ⟨trace,(report_size d _).trans observations.size,fun _ => reaches_iff run,validated,?_,?_⟩
  · intro pc h v seen
    have summary := observations.snapshot h
    rw [seen] at summary
    exact marks summary (validated pc v seen).carries
  intro pc h absent_
  have summary := observations.snapshot h
  rw [absent_] at summary
  exact blank pc summary

/-- Both masks in the ordinary source flow report agree with the
    actual frame throughout the feasible graph. The retained entry
    at each index also carries the successful local transfer. -/
theorem recorded (done : flow p d code quiet plan = .ok out) :
    ∃ table, Recorded (config p d code quiet plan) out table := by
  obtain ⟨rows,ran,rfl⟩ := flow_iff.mp done
  obtain ⟨_,history,entry,run⟩ := walkStates_iff.mp ran
  exact ⟨_,recorded_run d entry run⟩

end Vive.Core.Check.Flow
