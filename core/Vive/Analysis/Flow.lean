import Std

namespace Vive.Analysis

/-- Limit remembered owner facts per edge. Dropping a fact keeps the original
    access checked and bounds the cost of intersections at wide joins. -/
def factLimit : Nat := 32

private def factAt (a : Array (Option α)) (i : Nat) : Option α := (a[i]?).join

def containsFact [BEq α] (join : α → α → α) (stored : Option α) (incoming : α) : Bool :=
  stored.any fun f => f == incoming || join f incoming == f

/-- Visit an index range without allocating a list of labels. -/
@[specialize] private def allIndices (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allIndices p n

private theorem allIndices_eq (p : Nat → Bool) (n : Nat) :
    allIndices p n = (List.range n).all p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allIndices, List.range_succ, ih, Bool.and_comm]

/-- Check a forward solution independently of the visitation order. A reachable
    label must account for *every* incoming edge, including loop backedges. -/
def closed [BEq α] (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) (a : Array (Option α)) : Bool :=
  containsFact join (factAt a 0) entry &&
    allIndices (fun pc => (factAt a pc).all fun f =>
      (transfer pc f).all fun (dst, out) => containsFact join (factAt a dst) out) a.size

/-- Visit earlier checked PCs first when joins and loop headers follow their
    incoming definitions in source order. The closure check is order-independent. -/
def inSourceOrder (pc : Nat) : List Nat → List Nat
  | [] => [pc]
  | next :: rest => if pc ≤ next then pc :: next :: rest else next :: inSourceOrder pc rest

/-- Worklist result before closure validation, with the number of blocks visited. -/
opaque iterate [BEq α] (size : Nat) (entry : α) (merge : Nat → Nat → α → α → α)
    (transfer : Nat → α → List (Nat × α))
    (enqueue : Nat → List Nat → List Nat := List.cons) : Nat × Option (Array (Option α)) := Id.run do
  if size == 0 then return (0,none)
  let mut facts := (Array.replicate size (none : Option α)).set! 0 (some entry)
  let mut pending := [0]
  let mut queued := (Array.replicate size false).set! 0 true
  for visit in [:32 * size + 1] do
    let pc :: rest := pending | return (visit,some facts)
    pending := rest
    queued := queued.set! pc false
    let some input := facts[pc]! | continue
    for (dst, out) in transfer pc input do
      -- A conservative transfer can enumerate an impossible outcome whose
      -- target was never required to exist by the checker.
      if dst ≥ size then return (visit+1,none)
      let mut next := out
      if let some old := facts[dst]! then
        if old == out then continue
        next := merge pc dst old out
        if old == next then continue
      facts := facts.set! dst (some next)
      unless queued[dst]! do
        pending := enqueue dst pending
        queued := queued.set! dst true
  return (32*size+1,none)

/-- Unreached labels have no facts. Exhaustion abandons the entire analysis;
    a partially visited CFG must never license removal of a check. -/
def forward [BEq α] (size : Nat) (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) : Option (Array (Option α)) := do
  let a ← (iterate size entry (fun _ _ => join) transfer).2
  if closed entry join transfer a then return a else none

theorem forward_closed [BEq α] {a : Array (Option α)}
    (produced : forward size entry join transfer = some a) :
    closed entry join transfer a = true := by
  unfold forward at produced
  cases h : (iterate size entry (fun _ _ => join) transfer).2 <;> simp [h] at produced
  exact produced.2 ▸ produced.1

/-- Concrete visits to procedure blocks. The pass supplies the meaning of one
    edge (which may include a call/return) and of its abstract facts. -/
inductive Visit (step : Nat → σ → Nat → σ → Prop) (initial : σ) : Nat → σ → Prop where
  | entry : Visit step initial 0 initial
  | next : Visit step initial pc x → step pc x dst y → Visit step initial dst y

/-- Local justifications for the entry, transfer, and join are sufficient to
    establish all facts used by codegen, including unreachability of a block
    marked `none`. No assumption on scheduler order or loop trip count. -/
theorem closed_facts_at_visit [BEq α] [LawfulBEq α] {meaning : Nat → α → σ → Prop}
    (accepted : closed entry join transfer a = true)
    (initialOK : meaning 0 entry initial)
    (joinOK : ∀ {pc old out x}, join old out == old → meaning pc out x → meaning pc old x)
    (edgeOK : ∀ {pc f x dst y}, meaning pc f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning dst out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning pc f x := by
  have valid := Bool.and_eq_true_iff.mp accepted
  have obtainFact : ∀ {pc out x}, containsFact join (factAt a pc) out = true →
      meaning pc out x → ∃ f, factAt a pc = some f ∧ meaning pc f x := by
    intro pc out x stored correct
    cases h : factAt a pc with
    | none => simp [containsFact, h] at stored
    | some f =>
      have covered : (f == out || join f out == f) = true := by simpa [containsFact, h] using stored
      obtain same | merged := Bool.or_eq_true_iff.mp covered
      · exact ⟨f, rfl, beq_iff_eq.mp same ▸ correct⟩
      · exact ⟨f, rfl, joinOK merged correct⟩
  induction visit with
  | entry => exact obtainFact valid.1 initialOK
  | @next pc x dst y _ taken ih =>
    obtain ⟨f, atPC, fit⟩ := ih
    obtain ⟨out, outgoing, fit'⟩ := edgeOK fit taken
    have bounded : pc < a.size := by
      by_cases h : pc < a.size
      · exact h
      · simp [factAt, getElem?_neg a pc h] at atPC
    have block := List.all_eq_true.mp ((allIndices_eq ..) ▸ valid.2) pc (List.mem_range.mpr bounded)
    rw [atPC] at block
    exact obtainFact (List.all_eq_true.mp block _ outgoing) fit'

theorem closed_facts_on_visit [BEq α] [LawfulBEq α] {meaning : α → σ → Prop}
    (accepted : closed entry join transfer a = true)
    (initialOK : meaning entry initial)
    (joinOK : ∀ {old out x}, join old out == old → meaning out x → meaning old x)
    (edgeOK : ∀ {pc f x dst y}, meaning f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning f x :=
  closed_facts_at_visit (meaning := fun _ => meaning) accepted initialOK joinOK edgeOK visit

theorem facts_on_visit [BEq α] [LawfulBEq α] {meaning : α → σ → Prop}
    (accepted : forward size entry join transfer = some a)
    (initialOK : meaning entry initial)
    (joinOK : ∀ {old out x}, join old out == old → meaning out x → meaning old x)
    (edgeOK : ∀ {pc f x dst y}, meaning f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning f x :=
  closed_facts_on_visit (forward_closed accepted) initialOK joinOK edgeOK visit

end Vive.Analysis
