-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanLiveness.Demand
import ViveProofs.Cost.Backward
import ViveProofs.Cost.BitClosure

/-! Demand for a loan follows a surviving slot backwards over a
    feasible exit, or follows a parent link at the same instruction.
    Characterize the result of the production lifetime analysis by
    finite derivations of these two rules from local reads. -/
namespace ViveProofs.Cost.Liveness

open Vive.Core Check.LoanLiveness
open Vive.Analysis (Links)
open Vive.Analysis.BitClosure (close)
open Bits (Subset Inside)
open Backward (Visit)

/-- Inputs to the backward phase, after restricting the links and
    instruction masks to the tracked slots. -/
structure Problem where
  can : Op → Bool
  code : Array Instr
  info : Array Uses
  parents : Links
  children : Links
  reverse : ∀ i j, j ∈ parents.neighbors i → i ∈ children.neighbors j

def Problem.reads (g : Problem) (pc : Nat) := g.code[pc]!.successors
def Problem.demand (g : Problem) (pc : Nat) (a : Array Nat) := demands g.can g.code[pc]! g.info[pc]! a
def Problem.bindings (g : Problem) := activeBindings g.can g.code g.info g.parents

def selected (parents : Links) (active : Nat → Option Nat) : Links :=
  parents.mapIdx fun i roots => selectedLinks (active i) roots

def Problem.parentsAt (g : Problem) (pc : Nat) :=
  match g.bindings with
  | none => g.parents
  | some active => selected g.parents (active.select (active.mask pc))

private theorem keep_subset (bits roots) : (keepLinks bits roots).Sublist roots := by
  induction roots generalizing bits with
  | nil => simp [keepLinks]
  | cons p ps ih =>
    simp only [keepLinks]
    split
    · simp
    split
    · exact List.Sublist.cons₂ p (ih _)
    · exact List.Sublist.cons p (ih _)

private theorem selected_at (ps : Links) (active : Nat → Option Nat) (i) :
    (selected ps active).neighbors i = selectedLinks (active i) (ps.neighbors i) := by
  by_cases h : i < ps.size
  · simp [selected,h]
  · rw [Links.neighbors_invalid _ i (by simpa [selected] using h),Links.neighbors_invalid ps i h]
    unfold selectedLinks
    split <;> rfl

theorem Problem.selected_subset (g : Problem) (pc i) :
    ((g.parentsAt pc).neighbors i).Sublist (g.parents.neighbors i) := by
  unfold parentsAt
  split
  · exact .refl _
  rw [selected_at]
  unfold selectedLinks
  split
  · exact .refl _
  exact keep_subset _ _

private theorem selected_cost (g : Problem) (pc) :
    BitClosure.links (g.parentsAt pc) ≤ BitClosure.links g.parents := by
  have size : (g.parentsAt pc).size = g.parents.size := by
    unfold Problem.parentsAt
    split <;> simp [selected]
  unfold BitClosure.links
  rw [size]
  exact Worklist.total_le fun i _ => (g.selected_subset pc i).length_le

private theorem walk_result (h : BitClosure.Run (selected ps active) s xs out) :
    walkBindings ps active s = out := by
  induction h with
  | done zero => rw [walkBindings]; simp [zero]
  | pop more _ ih =>
    rw [walkBindings]
    simp only [beq_iff_eq,more,↓reduceIte]
    simpa only [Vive.Analysis.BitClosure.State.advance,selected_at] using ih

def Problem.step (g : Problem) (pc : Nat) (a : Array Nat) :=
  close (g.parentsAt pc) (g.demand pc a)

def Problem.advance (g : Problem) :=
  match g.bindings with
  | none => if g.parents.all List.isEmpty then g.demand else transfer g.can g.code g.info g.parents g.children
  | some active => active.transfer g.can g.code g.info g.parents g.children

def Problem.live (g : Problem) := loanDemand g.can g.code g.info g.parents g.children

def Feasible (can : Op → Bool) := ∀ op, can op → op.canTakeFailure

theorem feasible (quiet) : Feasible (canRefuse quiet) := by
  intro op
  unfold canRefuse
  split
  · intro _; rfl
  · exact id

def Targets (code : Array Instr) := ∀ pc < code.size, ∀ dst ∈ code[pc]!.successors, dst < code.size

structure Ready (g : Problem) (slots : Nat) : Prop where
  edges : Targets g.code
  widths : g.info.size = g.code.size
  roots : ∀ i < g.code.size, Inside slots g.info[i]!.read
  targets : BitClosure.Targets slots g.parents
  refusal : Feasible g.can

/-- The exit can be taken, and it preserves the previous value of
    this slot. A jump preserves every slot. -/
def carries (can : Op → Bool) (ins : Instr) (u : Uses) (dst slot : Nat) : Prop :=
  match ins with
  | .jump k => dst = k
  | .step op yes no => (dst = yes ∧ ¬u.yes.written.testBit slot) ∨
      (dst = no ∧ can op ∧ ¬u.no.written.testBit slot)
  | _ => False

theorem successor (allowed : Feasible can) (hit : carries can ins u dst slot) : dst ∈ ins.successors := by
  cases ins <;> simp [carries,Instr.successors,Instr.edges] at *
  · rcases hit with ⟨eq,_⟩|⟨eq,ok,_⟩
    · exact .inl eq
    exact .inr ⟨allowed _ ok,eq⟩
  · exact hit

theorem without_iff (bits killed i : Nat) :
    (without bits killed).testBit i ↔ bits.testBit i ∧ ¬killed.testBit i := by
  simp only [without,Nat.testBit_xor,Nat.testBit_and]
  cases bits.testBit i <;> cases killed.testBit i <;> simp

theorem demands_iff (can ins u a i) : (demands can ins u a).testBit i ↔
    u.read.testBit i ∨ ∃ dst, carries can ins u dst i ∧ a[dst]!.testBit i := by
  cases ins <;> simp [demands,carries,without_iff]
  rename_i op yes no
  cases can op <;> simp [without_iff,or_and_right,exists_or,and_assoc,and_comm]

variable {g : Problem} {slots pc i : Nat}

def Problem.carries (g : Problem) (pc dst slot : Nat) := Liveness.carries g.can g.code[pc]! g.info[pc]! dst slot

private theorem Ready.bound (ok : Ready g slots) (pc_ : pc < g.code.size)
    (a : Array Nat) (rows : ∀ j ∈ g.reads pc, Inside slots a[j]!) : Inside slots (g.demand pc a) := by
  intro i hit
  rcases (demands_iff ..).mp hit with local_ | ⟨dst,e,h⟩
  · exact ok.roots pc pc_ i local_
  exact rows dst (successor ok.refusal e) i h

private theorem Ready.selectedTargets (ok : Ready g slots) (pc) :
    BitClosure.Targets slots (g.parentsAt pc) :=
  fun i j hit => ok.targets i j ((g.selected_subset pc i).subset hit)

theorem Ready.rules (ok : Ready g slots) : Backward.Rules g.code.size slots g.reads g.step := by
  refine ⟨ok.edges,fun pc hi a rows => BitClosure.inside (ok.bound hi a rows) (ok.selectedTargets pc),?_⟩
  intro pc _ a b sub
  apply BitClosure.monotone
  intro i hit
  rw [Problem.demand,demands_iff] at hit ⊢
  rcases hit with local_ | ⟨dst,e,h⟩
  · exact .inl local_
  exact .inr ⟨dst,e,sub dst (successor ok.refusal e) i h⟩

private def Closed (ps : Links) (mask : Nat) :=
  ∀ i, mask.testBit i → ∀ j ∈ ps.neighbors i, mask.testBit j

private theorem closed_close : Closed ps (close ps bits) :=
  fun _ hit _ edge => BitClosure.close_iff.mpr (.step (BitClosure.close_iff.mp hit) edge)

private theorem Closed.union (a : Closed ps x) (b : Closed ps y) : Closed ps (x ||| y) := by
  intro i hit j edge
  simp only [Nat.testBit_or,Bool.or_eq_true] at hit ⊢
  exact hit.imp (fun h => a i h j edge) (fun h => b i h j edge)

private def Known (ps : Links) (seed bits : Nat) := Subset bits seed ∧ Closed ps bits

private theorem known_zero : Known ps seed 0 := by simp [Known,Bits.Subset,Closed]

private theorem Known.union (a : Known ps seed x) (b : Known ps seed y) : Known ps seed (x ||| y) :=
  ⟨by simpa using a.1.union b.1,a.2.union b.2⟩

private theorem retained_known {ps kids : Links}
    (rev : ∀ i j, j ∈ ps.neighbors i → i ∈ kids.neighbors j) (h : Closed ps old) :
    Known ps seed (retained kids seed old) := by
  let keep := old &&& seed
  let j := (without old seed).log2
  change Known ps seed (if keep == old then old else
    if without old seed == 1 <<< j && (kids.neighbors j).all (!keep.testBit ·) then keep else 0)
  have both i : keep.testBit i ↔ old.testBit i ∧ seed.testBit i := by simp [keep]
  split
  · rename_i eq
    exact ⟨fun i hit => ((both i).mp (by rwa [beq_iff_eq.mp eq])).2,h⟩
  split
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨sole,unused⟩ := ok
    refine ⟨fun i hit => ((both i).mp hit).2,?_⟩
    intro i hit k edge
    have oldK := h i ((both i).mp hit).1 k edge
    by_cases still : seed.testBit k
    · exact (both k).mpr ⟨oldK,still⟩
    have missing := (without_iff old seed k).mpr ⟨oldK,still⟩
    rw [sole,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at missing
    subst k
    simpa [hit] using unused i (rev i j edge)
  · exact known_zero

private theorem included : Subset bits (close ps bits) := fun _ h => BitClosure.close_iff.mpr (.root h)

private theorem Known.reuse (h : Known ps seed bits) :
    Vive.Analysis.BitClosure.walk ps ⟨seed,seed ^^^ bits⟩ = close ps seed :=
  (BitClosure.resume h.1 h.2).choose_spec.choose_spec.1.result

private theorem carry_eq {ps kids : Links} {same : Nat → Bool}
    {walk : Vive.Analysis.BitClosure.State → Nat}
    (current : Closed ps a[pc]!)
    (rev : ∀ i j, j ∈ ps.neighbors i → i ∈ kids.neighbors j)
    (rows : ∀ j, same j → Closed ps a[j]!)
    (run : ∀ seed bits, Known ps seed bits → walk ⟨seed,seed ^^^ bits⟩ = close ps seed) :
    carryDemand can ins u kids same walk pc a = close ps (demands can ins u a) := by
  simp only [carryDemand]
  split
  · rename_i eq
    rw [beq_iff_eq.mp eq]
    exact included.eq (BitClosure.least (Subset.refl _) current)
  apply run
  have kept (j seed) : Known ps seed (if same j then retained kids seed a[j]! else 0) := by
    split
    · exact retained_known rev (rows _ (by assumption))
    · exact known_zero
  split
  · exact kept _ _
  · apply Known.union (kept _ _)
    split <;> first | exact kept _ _ | exact known_zero
  · exact known_zero

private theorem agrees (live_ : ∀ j : Nat, Closed (g.parentsAt j) a[j]!) :
    g.advance pc a = g.step pc a := by
  cases e : g.bindings with
  | some active =>
    simp only [Problem.advance,Problem.step,e,Problem.demand,BindingSites.transfer]
    apply carry_eq (live_ pc)
    · exact fun i j hit => g.reverse i j ((g.selected_subset pc i).subset hit)
    · intro j eq
      simpa only [Problem.parentsAt,e,beq_iff_eq.mp eq] using live_ j
    · intro seed bits known
      simp only [Problem.parentsAt,e] at known ⊢
      exact walk_result (BitClosure.resume known.1 known.2).choose_spec.choose_spec.1
  | none => ?_
  simp only [Problem.advance,Problem.step,Problem.parentsAt,e,Problem.demand] at live_ ⊢
  split
  · rename_i empty
    apply included.eq
    apply BitClosure.least (Subset.refl _)
    intro i _ j edge
    by_cases h : i < g.parents.size
    · have no : g.parents[i] = [] := by simpa using Array.all_eq_true.mp empty i h
      simp [h,no] at edge
    · simp [Links.neighbors_invalid _ _ h] at edge
  exact carry_eq (live_ pc) g.reverse (fun j _ => live_ j) (fun _ _ h => h.reuse)

private theorem same_trace (run : Backward.Run ps g.step todo a xs b)
    (ready : ∀ v ∈ xs, v.input < v.state.size) (rows : ∀ j : Nat, Closed (g.parentsAt j) a[j]!) :
    Backward.Run ps g.advance todo a xs b := by
  induction run with
  | done => exact .done
  | skip eq _ ih => exact .skip ((agrees rows).trans eq) (ih (List.forall_mem_cons.mp ready).2 rows)
  | @grow pc a rest xs out ne _ ih =>
    refine .grow (by rwa [agrees rows]) ?_
    rw [agrees rows]
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp ready
    apply ih more
    intro j
    by_cases same : j = pc
    · subst j
      rw [Backward.put _ _ _ here]
      exact closed_close
    rw [Backward.other _ _ _ _ same]
    exact rows j

/-- Reusing closed rows preserves every visit, even on a backedge. -/
theorem accelerated (run : Backward.Run ps g.step todo (Array.replicate n 0) xs out)
    (ready : ∀ v ∈ xs, v.input < v.state.size) :
    Backward.Run ps g.advance todo (Array.replicate n 0) xs out := by
  apply same_trace run ready
  intro j
  by_cases h : j < n <;>
    simp [getElem!_def,Array.getElem?_replicate,h,Closed,show (default : Nat) = 0 from rfl]

theorem live_eq (ok : Ready g slots) :
    g.live = Vive.Analysis.Backward.solve g.code.size g.reads g.step := by
  have eq : g.live = Vive.Analysis.Backward.solve g.code.size g.reads g.advance := by
    cases h : activeBindings g.can g.code g.info g.parents <;>
      simp only [Problem.live,loanDemand,Problem.advance,Problem.bindings,h] <;> rfl
  rw [eq]
  obtain ⟨_,c⟩ := Backward.solved ok.rules
  apply Backward.Run.result (accelerated c.trace ?_)
  intro v hv
  have front := c.fronts v hv
  rw [front.valid.1]
  exact front.ready _ List.mem_cons_self

inductive Needed (g : Problem) : Nat → Nat → Prop where
  | read (here : site < g.code.size) (hit : g.info[site]!.read.testBit slot) : Needed g site slot
  | edge (here : site < g.code.size) (stay : g.carries site dst slot) (after : Needed g dst slot) :
      Needed g site slot
  | parent (before : Needed g site child) (link : slot ∈ (g.parentsAt site).neighbors child) : Needed g site slot

private theorem Needed.site (h : Needed g pc i) : pc < g.code.size := by
  induction h <;> assumption

private def Sound (g : Problem) (a : Array Nat) : Prop :=
  a.size = g.code.size ∧ ∀ pc < g.code.size, ∀ i, a[pc]!.testBit i → Needed g pc i

private theorem Sound.transfer (h : Sound g a) (ok : Ready g slots) (here : pc < g.code.size)
    (hit : (g.step pc a).testBit i) : Needed g pc i := by
  have derived := BitClosure.close_iff.mp hit
  clear hit
  induction derived with
  | root e =>
    rcases (demands_iff ..).mp e with local_ | ⟨dst,stay,after⟩
    · exact .read here local_
    exact .edge here stay (h.2 _ (ok.edges pc here dst (successor ok.refusal stay)) _ after)
  | step _ link ih => exact .parent ih link

private theorem sound (ok : Ready g slots) : Sound g g.live := by
  rw [live_eq ok]
  obtain ⟨_,c⟩ := Backward.solved ok.rules
  apply c.preserves (p := Sound g)
  · refine ⟨by simp,fun pc hi => ?_⟩
    simp [getElem!_def,Array.getElem?_replicate,hi]
  intro pc hi a s
  refine ⟨by simp [s.1],fun j hj i hit => ?_⟩
  by_cases same : j = pc
  · subst j
    rw [Backward.put a pc _ (s.1.symm ▸ hi)] at hit
    exact s.transfer ok hi hit
  rw [Backward.other _ _ _ _ same] at hit
  exact s.2 j hj _ hit

theorem least (ok : Ready g slots) : Backward.Least g.code.size slots g.step g.live := by
  rw [live_eq ok]
  exact Backward.fixed_point ok.rules

private theorem complete (ok : Ready g slots) (needed : Needed g pc i) : g.live[pc]!.testBit i := by
  have eq (pc : Nat) (h : pc < g.code.size) :
      g.live[pc]! = close (g.parentsAt pc) (g.demand pc g.live) := (least ok).fixed pc h
  induction needed with
  | read here hit =>
    rw [eq _ here,BitClosure.close_iff]
    exact .root ((demands_iff ..).mpr (.inl hit))
  | edge here stay _ ih =>
    rw [eq _ here,BitClosure.close_iff]
    exact .root ((demands_iff ..).mpr (.inr ⟨_,stay,ih⟩))
  | parent before link ih =>
    rw [eq _ before.site,BitClosure.close_iff] at ih ⊢
    exact .step ih link

/-- A slot is live before an instruction exactly when a local read
    demands its value, possibly through preserved exits and parents. -/
theorem live_iff (ok : Ready g slots) (here : pc < g.code.size) : g.live[pc]!.testBit i ↔ Needed g pc i :=
  ⟨(sound ok).2 pc here i,complete ok⟩

def Problem.limit (g : Problem) (slots : Nat) := g.code.size + slots * Backward.edges g.code.size g.reads

theorem Problem.limit_le (g : Problem) (slots : Nat) : g.limit slots ≤ g.code.size + slots * (g.code.size * 2) := by
  have fanout (ins : Instr) : ins.successors.length ≤ 2 := by
    cases ins <;> simp [Instr.successors,Instr.edges]
    split <;> simp
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa [Backward.edges,Problem.reads] using Worklist.total_le (n := g.code.size) (f := fun pc => (g.reads pc).length)
    (g := fun _ => 2) (fun pc _ => fanout g.code[pc]!)

/-- Slots visited when the reference transfer closes the entire demand. -/
def expanded (g : Problem) (slots : Nat) (v : Visit) :=
  (List.range slots).filter (g.step v.input v.state).testBit

def pops (g : Problem) (slots : Nat) (v : Visit) := (expanded g slots v).length
def tests (g : Problem) (slots : Nat) (v : Visit) := BitClosure.tests (g.parentsAt v.input) (expanded g slots v)

/-- Membership tests charge each parent link at each visited child. -/
structure Inner (g : Problem) (slots : Nat) (v : Visit) (ys : List Nat) : Prop where
  trace : let seed := g.demand v.input v.state
    BitClosure.Run (g.parentsAt v.input) ⟨seed,seed⟩ ys (g.step v.input v.state)
  exact_ : BitClosure.Census (g.parentsAt v.input) (g.demand v.input v.state) ys (g.step v.input v.state)
  length : ys.length = pops g slots v
  cost : BitClosure.tests (g.parentsAt v.input) ys = tests g slots v
  width : pops g slots v ≤ slots
  links : tests g slots v ≤ BitClosure.links g.parents

private theorem inner (ok : Ready g slots) (pc_ : v.input < g.code.size)
    (rows : Backward.Valid g.code.size slots v.state) : ∃ ys, Inner g slots v ys := by
  have roots := ok.bound pc_ v.state (fun j hj => rows.2 j (ok.edges v.input pc_ j hj))
  have valid := BitClosure.inside roots (ok.selectedTargets v.input)
  obtain ⟨ys,run,c,len,width,links⟩ := BitClosure.measured roots (ok.selectedTargets v.input)
  have p : ys.length = pops g slots v := by
    simpa [Bits.count,List.countP_eq_length_filter,pops,expanded,Problem.step] using len
  have t : BitClosure.tests (g.parentsAt v.input) ys = tests g slots v := c.cost valid _
  exact ⟨ys,run,c,p,t,p ▸ width,t ▸ Nat.le_trans links (selected_cost g v.input)⟩

/-- Closing a subset from scratch cannot exceed the full traversal cost. -/
theorem Inner.remainder (h : Inner g slots v ys) (sub : Subset seed (g.demand v.input v.state)) :
    ∃ zs, BitClosure.Run (g.parentsAt v.input) ⟨seed,seed⟩ zs (close (g.parentsAt v.input) seed) ∧
      zs.length ≤ pops g slots v ∧ BitClosure.tests (g.parentsAt v.input) zs ≤ tests g slots v := by
  obtain ⟨zs,run,c⟩ := BitClosure.traversal (g.parentsAt v.input) seed
  have reached : ∀ i ∈ zs, i ∈ ys := fun i hit => (h.exact_.visited i).mpr
    (BitClosure.monotone sub i ((c.visited i).mp hit))
  have bound (price : Nat → Nat) : Worklist.weight price zs ≤ Worklist.weight price ys :=
    Worklist.within c.once (fun i hit _ => reached i hit)
  refine ⟨zs,run,?_,?_⟩
  · simpa [h.length] using bound (fun _ => 1)
  rw [← h.cost]
  exact bound _

/-- The counts of reused and newly visited slots and links add up
    to the counts of a full traversal. -/
theorem Inner.resume (h : Inner g slots v ys) (sub : Subset known (g.demand v.input v.state))
    (closed : ∀ i, known.testBit i → ∀ j ∈ (g.parentsAt v.input).neighbors i, known.testBit j) :
    let seed := g.demand v.input v.state
    ∃ zs done, BitClosure.Run (g.parentsAt v.input) ⟨seed,seed ^^^ known⟩ zs (g.step v.input v.state) ∧
      BitClosure.Census (g.parentsAt v.input) known done known ∧
      zs.length + done.length = pops g slots v ∧
      BitClosure.tests (g.parentsAt v.input) zs + BitClosure.tests (g.parentsAt v.input) done = tests g slots v := by
  obtain ⟨zs,done,run,c,k⟩ := BitClosure.resume sub closed
  have both (i) : i ∈ zs.reverse ++ done ↔ i ∈ ys := (c.visited i).trans (h.exact_.visited i).symm
  have same (price : Nat → Nat) : Worklist.weight price (zs.reverse ++ done) = Worklist.weight price ys :=
    Nat.le_antisymm (Worklist.within c.once (fun i e _ => (both i).mp e))
      (Worklist.within h.exact_.once (fun i e _ => (both i).mpr e))
  refine ⟨zs,done,run,k,?_,?_⟩
  · simpa [h.length] using same (fun _ => 1)
  rw [← h.cost]
  simpa [BitClosure.tests,Worklist.weight_append] using same (fun i => ((g.parentsAt v.input).neighbors i).length)

structure Work (g : Problem) (slots : Nat) (xs : List Visit) : Prop where
  traversal : Backward.Certificate g.code.size slots g.reads g.step xs
  closure : ∀ v ∈ xs, ∃ ys, Inner g slots v ys
  transfers : xs.length ≤ g.limit slots
  expansions : Worklist.weight (pops g slots) xs ≤ g.limit slots * slots
  tests : Worklist.weight (tests g slots) xs ≤ g.limit slots * BitClosure.links g.parents

/-- The accelerated solver makes the same visits. The inner counts are
    exact for full closure and bound expansions and parent tests when
    propagation skips the walk or reuses a closed subset of the demand. -/
theorem measured (ok : Ready g slots) : ∃ xs, Work g slots xs := by
  obtain ⟨xs,c⟩ := Backward.solved ok.rules
  have time := c.bound.1
  have calls (v : Visit) (hv : v ∈ xs) : ∃ ys, Inner g slots v ys :=
    inner ok ((c.fronts v hv).ready _ List.mem_cons_self) (c.fronts v hv).valid
  refine ⟨xs,c,calls,time,?_,?_⟩
  · exact Nat.le_trans (Worklist.weight_le _ xs (fun v hv => (calls v hv).choose_spec.width)) (Nat.mul_le_mul_right _ time)
  · exact Nat.le_trans (Worklist.weight_le _ xs (fun v hv => (calls v hv).choose_spec.links)) (Nat.mul_le_mul_right _ time)

end ViveProofs.Cost.Liveness
