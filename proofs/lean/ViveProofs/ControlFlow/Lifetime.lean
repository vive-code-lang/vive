-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Resolution

/-! Lifetime insertion adds a chain of ends before an existing
    destination. New instructions point backwards into the growing
    array, and the originating edge targets the new chain's head. -/
namespace ViveProofs.ControlFlow.Lifetime

open Vive.Core Check.LoanLiveness

private theorem push (g : Graph code) (ok : Within code.size ins) : Graph (code.push ins) := by
  refine ⟨by simp,?_⟩
  intro op e
  have here : Within code.size op := by
    rcases Array.mem_push.mp e with hold | rfl
    · exact g.edges op hold
    · exact ok
  exact here.le (by simp)

private theorem update (g : Graph code) (good : Within code.size ins) : Graph (code.set! i ins) := by
  refine ⟨by simpa using g.entry,?_⟩
  intro op e
  rw [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds]
  obtain ⟨j,where_⟩ := Array.mem_iff_getElem?.mp e
  by_cases same : i = j
  · subst j
    have inside : i < code.size := by simpa using (Array.getElem?_eq_some_iff.mp where_).1
    have eq : op = ins := by simpa [Array.set!,inside] using where_.symm
    rw [eq]; exact good
  have hit : code[j]? = some op := by simpa [Array.set!,Array.getElem?_setIfInBounds,same] using where_
  exact g.edges op (Array.mem_iff_getElem?.mpr ⟨j,hit⟩)

/-- Each input edge can add one group end, and at most one return per
    local loan if the plan includes octet descriptors. -/
def allowance (p : Plan) := if p.lenders.isEmpty then 1 else p.locals.length + 1

private structure Grown (base cost : Nat) (ops : Array Instr) (lines : Array Line) : Prop where
  graph : Graph ops
  width : lines.size = ops.size
  lower : base ≤ ops.size
  upper : ops.size ≤ base + cost

private theorem Grown.weaken (h : Grown b c ops ls) (more : c ≤ d) : Grown b d ops ls :=
  ⟨h.graph,h.width,h.lower,Nat.le_trans h.upper (Nat.add_le_add_left more b)⟩

private theorem Grown.trans (h : Grown b c ops ls) (next : Grown ops.size d more lines) :
    Grown b (c+d) more lines :=
  ⟨next.graph,next.width,Nat.le_trans h.lower next.lower,by have := h.upper; have := next.upper; omega⟩

private theorem start (g : Graph ops) (width : lines.size = ops.size) (charge) : Grown ops.size charge ops lines :=
  ⟨g,width,Nat.le_refl _,by omega⟩

private abbrev Tail := Nat × Array Instr × Array Line
private def Points (base charge : Nat) (tail : Tail) :=
  tail.1 < tail.2.1.size ∧ Grown base charge tail.2.1 tail.2.2

private theorem Points.prepend {tail : Tail} (ok : Points n c tail) (op : Op) (line : Line) :
    Points n (c+1) (tail.2.1.size,tail.2.1.push (.step op tail.1 tail.1),tail.2.2.push line) := by
  obtain ⟨dst,shape,width,lo,hi⟩ := ok
  refine ⟨by simp,push shape ⟨dst,dst⟩,by simp [width],?_,?_⟩ <;> simp only [Array.size_push] <;> omega

private theorem Points.weaken (h : Points n c tail) (le : c ≤ d) : Points n d tail :=
  ⟨h.1,h.2.weaken le⟩

private theorem returns {f : Tail → Nat → Tail} (xs : List Nat) (tail : Tail) (h : Points n c tail)
    (step : ∀ t a i, Points n a t → Points n (a+1) (f t i)) :
    Points n (c+xs.length) (xs.foldl f tail) := by
  induction xs generalizing tail c with
  | nil => exact h
  | cons x xs ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (f tail x) (step tail c x h)

private theorem filtered {f : Tail → Nat → Tail} {test : Nat → Bool} {xs : List Nat} (h : Points n 1 tail)
    (step : ∀ t a i, Points n a t → Points n (a+1) (f t i)) :
    Points n (xs.length+1) ((xs.filter test).foldl f tail) :=
  (returns (xs.filter test) _ h step).weaken (by have := List.length_filter_le test xs; omega)

private theorem edge (p : Plan) (g : Graph ops) (width : lines.size = ops.size) (dstOk : dst < ops.size) :
    Points ops.size (allowance p) (p.edge d pc dst e ops lines) := by
  have source : Points ops.size 0 (dst,ops,lines) := ⟨dstOk,start g width 0⟩
  unfold Plan.edge
  dsimp only
  split
  · exact source.weaken (by omega)
  split
  · rename_i empty
    simp only [allowance, empty,if_true]
    exact source.prepend _ _
  · rename_i nonempty
    simp only [allowance, if_neg nonempty]
    apply filtered (source.prepend _ _)
    rintro ⟨k,code,ls⟩ a i h
    dsimp only
    split
    · exact h.weaken (by omega)
    · exact h.prepend _ _

private theorem Grown.set (g : Grown n c ops lines) (fit : Within ops.size ins) : Grown n c (ops.set! pc ins) lines :=
  ⟨update g.graph fit,by simpa using g.width,by simpa using g.lower,by simpa using g.upper⟩

private theorem insert (p : Plan) (g : Graph ops) (width : lines.size = ops.size) (fit : Within ops.size ins) :
    let next := p.insert d pc ins ops lines
    Grown ops.size (allowance p + allowance p) next.1 next.2 := by
  cases ins with
  | jump | ret | fault => exact start g width _
  | step op yes no =>
    let u := p.info[pc]!
    let a := p.edge d pc yes u.yes ops lines
    let b := if p.canRefuse op then p.edge d pc no u.no a.2.1 a.2.2
      else if yes != no && p.first.contains pc then (no,a.2) else a
    have first : Points ops.size (allowance p) a := edge p g width fit.1
    have other := Nat.lt_of_lt_of_le fit.2 first.2.lower
    have second : Points a.2.1.size (allowance p) b := by
      unfold b
      split
      · exact edge p first.2.graph first.2.width other
      split
      · exact ⟨other,start first.2.graph first.2.width _⟩
      · exact ⟨first.1,start first.2.graph first.2.width _⟩
    have move : Within b.2.1.size (.step op a.1 b.1) := ⟨Nat.lt_of_lt_of_le first.1 second.2.lower,second.1⟩
    exact (first.2.trans second.2).set move

private abbrev State := MProd (Array Line) (Array Instr)

private theorem fold {f : State → α → State} {xs : List α} {s : State}
    (ok : Grown base used s.2 s.1) (last : used + xs.length * fee = limit)
    (next : ∀ (state : State) budget x, Grown base budget state.2 state.1 →
      Grown state.2.size fee (f state x).2 (f state x).1) :
    let out := xs.foldl f s
    Grown base limit out.2 out.1 := by
  induction xs generalizing s used with
  | nil => simpa [←last] using ok
  | cons x xs ih =>
    apply ih (ok.trans (next s used x ok))
    simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using last

private def fee (p : Plan) := allowance p + allowance p

private theorem applied (p : Plan) (input : Aligned d code) :
    let out := p.apply d code
    Grown code.size (code.size * fee p) out.2 out.1.body := by
  simp only [Plan.apply,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  apply fold (used := 0) (fee := fee p)
  · exact start input.toGraph input.width _
  · simp
  · rintro ⟨lines,ops⟩ budget ⟨pc,range⟩ current
    have bound : pc < code.size := by simpa using range
    have fit := (input.edges code[pc] (Array.getElem_mem bound)).le current.lower
    exact insert (d := d) (pc := pc) p current.graph current.width fit

theorem applied_shape (p : Plan) (input : Aligned d code) :
    let out := p.apply d code
    Aligned out.1 out.2 ∧ code.size ≤ out.2.size ∧
      out.2.size ≤ code.size + code.size * (allowance p + allowance p) := by
  have result := applied p input
  have same : (p.apply d code).1.labels = d.labels := rfl
  have bound := result.lower
  rw [←input.width,←result.width] at bound
  refine ⟨⟨result.graph,result.width,⟨Nat.lt_of_lt_of_le input.labelled.entry bound,?_⟩⟩,result.lower,result.upper⟩
  exact fun x h => Nat.lt_of_lt_of_le (input.labelled.labels x (same ▸ h)) bound

theorem scope_width (d : Proc) : (ValueInputs.bodyScope d).slots.length = d.slots.length := by
  unfold ValueInputs.bodyScope
  split <;> simp [Id.run,Proc.slots]

private theorem counted (d : Proc) (f : Slot × Nat → Option Nat) :
    ((ValueInputs.bodyScope d).slots.toArray.toList.zipIdx.filterMap f).length ≤ d.slots.length := by
  simpa [scope_width] using List.length_filterMap_le f (ValueInputs.bodyScope d).slots.toArray.toList.zipIdx

theorem allowance_bound (d : Proc) : allowance (plan callees quiet d code) ≤ d.slots.length+1 := by
  have h : (plan callees quiet d code).locals.length ≤ d.slots.length := by
    unfold plan
    exact counted d _
  unfold allowance
  split <;> omega

/-- The initial instruction count and frame width bound the number of
    instructions after edge-local lifetime insertion. The original
    labels still address locatable PCs. -/
theorem elaborated (input : Aligned d code) :
    let out := elaborate callees quiet d code
    Aligned out.1 out.2 ∧ code.size ≤ out.2.size ∧ out.2.size ≤ code.size * (2 * d.slots.length + 3) := by
  unfold elaborate
  have expanded := Nat.mul_le_mul_left code.size (show 1 ≤ 2*d.slots.length+3 by omega)
  split
  · exact ⟨input,Nat.le_refl _,by simpa using expanded⟩
  · let p := plan callees quiet d code
    obtain ⟨shape,lower,upper⟩ := applied_shape p input
    have budget : allowance p ≤ d.slots.length+1 := allowance_bound d
    have limit := Nat.mul_le_mul_left code.size (show 1 + (allowance p + allowance p) ≤ 2*d.slots.length+3 by omega)
    rw [Nat.mul_add,Nat.mul_one] at limit
    exact ⟨shape,lower,Nat.le_trans upper limit⟩

end ViveProofs.ControlFlow.Lifetime
