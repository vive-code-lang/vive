import Vive.Values.Optimize.FixedGroups
import Vive.Values.SlotUse

/-! Recover a structured loop without changing the checks or effects in its body. -/
namespace Vive.Values.StructuredLoop

private def straight (p : CheckedProc) (head finish pc : Nat) : Bool :=
  match p.code[pc]? with
  | some (.step _ yes no) => yes == pc+1 && (no == pc+1 || no < head || finish ≤ no)
  | _ => false

/-- Exposing consecutive induction values can simplify a lookup, address or
    helper argument. A recurrence that only uses the counter to stop stays compact. -/
private def usesIndex (i : Nat) : Op → Bool
  | .call _ _ args _ => args.contains i
  | .lookup j _ => j == i
  | .set _ a | .load _ _ a | .byteLoad _ _ a _ => SlotUse.argUses i a
  | .bin _ _ a b | .byteStore _ a b _ => SlotUse.argUses i a || SlotUse.argUses i b
  | _ => false

structure Loop (p : CheckedProc) where
  head : Nat
  finish : Nat
  index : Nat
  limit : Arg
  header : p.code[head]? = some (.step (.cmp .lt (.reg index) limit) (head+1) finish)
  back : p.code[finish-1]? = some (.jump head)
  path : (List.range' (head+1) (finish-head-2)).all (straight p head finish) = true
  increment : ∃ no, WordUpdate.At p (finish-2) index 1 (finish-1) no

private def at? (p : CheckedProc) (head enclosing : Nat) : Option (Loop p) := do
  match test : p.code[head]? with
  | some (.step (.cmp .lt (.reg index) limit) first finish) =>
    let size := finish-head-2
    guard (finish ≤ p.code.size)
    match limit with
    | .lit n => guard (8 ≤ size && size ≤ 64 && 16 ≤ n && n ≤ 256 && n % 8 == 0)
    | .reg _ => guard (finish < enclosing && 4 ≤ size && size ≤ 24)
    match latch : p.code[finish-1]? with
    | some (.jump dest) =>
      let step ← WordUpdate.read? p (finish-2)
      guard <| (List.range' (head+1) (finish-head-3)).any fun pc => match p.code[pc]? with
        | some (.step op ..) => usesIndex index op
        | _ => false
      if shape : first = head+1 ∧ dest = head ∧ step.slot = index ∧ step.delta = 1 ∧
          step.yes = finish-1 ∧ (List.range' (head+1) (finish-head-2)).all (straight p head finish) = true then
        let ⟨entry,back,counter,one,next,path⟩ := shape
        return ⟨head,finish,index,limit,by simpa [entry] using test,by simpa [back] using latch,
          path,step.no,by simpa [counter,one,next] using step.atPC⟩
      else none
    | _ => none
  | _ => none

def select (p : CheckedProc) : List (Loop p) := Id.run do
  if p.code.size < 10 then return []
  -- Record actual backedges. A refusal handler can sit between an outer
  -- loop's backedge and its ordinary exit.
  let mut ends := Array.replicate p.code.size 0
  for pc in [:p.code.size] do
    if let .jump head := p.code[pc]! then
      if head < pc then ends := ends.set! head (pc+1)
  let mut loops := []
  let mut enclosing := 0
  for pc in [:p.code.size] do
    if let some (.step (.cmp .lt (.reg _) _) ..) := p.code[pc]? then
      if let some loop := at? p pc enclosing then loops := loop :: loops
    enclosing := max enclosing ends[pc]!
  return loops

/-- A short entry can bypass the second backedge test only when every
    continuing path advances the counter once and preserves the limit. -/
structure ShortTrip (p : CheckedProc) extends Loop p where
  bound : Nat
  atBound : limit = .reg bound
  frame : FixedGroups.stable p head finish bound = true
  lap : FixedGroups.Lap p head finish index
  unit : lap.stride = 1

def Loop.short? (loop : Loop p) : Option (ShortTrip p) := do
  match atBound : loop.limit with
  | .reg bound =>
    -- Peeling collection calls duplicated their setup in clear/refill loops
    -- and slowed a short vector fill. Keep scalar helpers eligible.
    guard <| (List.range' (loop.head+1) (loop.finish-loop.head-2)).all fun pc =>
      match p.code[pc]? with
      | some (.step (.call _ _ args _) ..) =>
        args.all fun i => (p.decl.slots[i]?).any (·.ty == .word)
      | _ => true
    if frame : FixedGroups.stable p loop.head loop.finish bound = true then
      let lap ← FixedGroups.readLap? p loop.head loop.finish loop.index
      if unit : lap.stride = 1 then return ⟨loop,bound,atBound,frame,lap,unit⟩
    none
  | .lit _ => none

/-- Each ordinary successful instruction falls through to the next original
    label. A refusal keeps its own successor. Nothing predicts the number of
    iterations, including when a call writes back the induction variable. -/
theorem Loop.body_edges (loop : Loop p) (member : pc ∈ List.range' (loop.head+1) (loop.finish-loop.head-2)) :
    ∃ op no, p.code[pc]? = some (.step op (pc+1) no) ∧
      (no = pc+1 ∨ no < loop.head ∨ loop.finish ≤ no) := by
  have edge := List.all_eq_true.mp loop.path pc member
  cases hit : p.code[pc]? with
  | none => simp [straight,hit] at edge
  | some ins =>
    cases ins with
    | step op yes no =>
      simp [straight,hit] at edge
      exact ⟨op,no,by simp [edge.1],by rcases edge.2 with (h|h)|h <;> simp_all⟩
    | jump | ret | fault => simp [straight,hit] at edge

end Vive.Values.StructuredLoop
