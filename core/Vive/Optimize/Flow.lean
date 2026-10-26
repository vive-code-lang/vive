import Std

namespace Vive.Optimize

/-- Limit remembered owner facts per edge. Dropping a fact keeps the original
    access checked and bounds the cost of intersections at wide joins. -/
def factLimit : Nat := 32

private def factAt (a : Array (Option α)) (i : Nat) : Option α := (a[i]?).join

def containsFact [BEq α] (join : α → α → α) (stored : Option α) (incoming : α) : Bool :=
  stored.any fun f => f == incoming || join f incoming == f

/-- Check a forward solution independently of the visitation order. A reachable
    label must account for *every* incoming edge, including loop backedges. -/
def closed [BEq α] (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) (a : Array (Option α)) : Bool :=
  containsFact join (factAt a 0) entry &&
    (List.range a.size).all fun pc => (factAt a pc).all fun f =>
      (transfer pc f).all fun (dst, out) => containsFact join (factAt a dst) out

private def solve [BEq α] (size : Nat) (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) : Option (Array (Option α)) := Id.run do
  if size == 0 then return none
  let mut facts := (Array.replicate size (none : Option α)).set! 0 (some entry)
  let mut pending := [0]
  let mut queued := (Array.replicate size false).set! 0 true
  for _ in [:32 * size + 1] do
    let pc :: rest := pending | return some facts
    pending := rest
    queued := queued.set! pc false
    let some input := facts[pc]! | continue
    for (dst, out) in transfer pc input do
      -- A conservative transfer can enumerate an impossible outcome whose
      -- target was never required to exist by the checker.
      if dst ≥ size then return none
      let old := facts[dst]!
      if old == some out then continue
      let merged := old.elim out (join · out)
      if old != some merged then
        facts := facts.set! dst (some merged)
        unless queued[dst]! do
          pending := dst :: pending
          queued := queued.set! dst true
  return none

/-- Unreached labels have no facts. Exhaustion abandons the entire analysis;
    a partially visited CFG must never license removal of a check. -/
def forward [BEq α] (size : Nat) (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) : Option (Array (Option α)) := do
  let a ← solve size entry join transfer
  if closed entry join transfer a then return a else none

theorem forward_closed [BEq α] {a : Array (Option α)}
    (produced : forward size entry join transfer = some a) :
    closed entry join transfer a = true := by
  unfold forward at produced
  cases h : solve size entry join transfer <;> simp [h] at produced
  exact produced.2 ▸ produced.1

/-- Concrete visits to procedure blocks. The pass supplies the meaning of one
    edge (which may include a call/return) and of its abstract facts. -/
inductive Visit (step : Nat → σ → Nat → σ → Prop) (initial : σ) : Nat → σ → Prop where
  | entry : Visit step initial 0 initial
  | next : Visit step initial pc x → step pc x dst y → Visit step initial dst y

/-- Local justifications for the entry, transfer, and join are sufficient to
    establish all facts used by codegen, including unreachability of a block
    marked `none`. No assumption on scheduler order or loop trip count. -/
theorem facts_on_visit [BEq α] [LawfulBEq α] {meaning : α → σ → Prop}
    (accepted : forward size entry join transfer = some a)
    (initialOK : meaning entry initial)
    (joinOK : ∀ {old out x}, join old out == old → meaning out x → meaning old x)
    (edgeOK : ∀ {pc f x dst y}, meaning f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning f x := by
  have valid := Bool.and_eq_true_iff.mp (forward_closed accepted)
  have obtainFact : ∀ {pc out x}, containsFact join (factAt a pc) out = true →
      meaning out x → ∃ f, factAt a pc = some f ∧ meaning f x := by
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
    have block := List.all_eq_true.mp valid.2 pc (List.mem_range.mpr bounded)
    rw [atPC] at block
    exact obtainFact (List.all_eq_true.mp block _ outgoing) fit'

end Vive.Optimize
