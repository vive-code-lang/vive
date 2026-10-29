import Vive.Values.Optimize.WordUpdate
import Vive.Values.Reference.Machine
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
  limit : UInt64
  header : p.code[head]? = some (.step (.cmp .lt (.reg index) (.lit limit)) (head+1) finish)
  back : p.code[finish-1]? = some (.jump head)
  path : (List.range' (head+1) (finish-head-2)).all (straight p head finish) = true
  increment : ∃ no, WordUpdate.At p (finish-2) index 1 (finish-1) no

private def at? (p : CheckedProc) (head : Nat) : Option (Loop p) := do
  match test : p.code[head]? with
  | some (.step (.cmp .lt (.reg index) (.lit limit)) first finish) =>
    -- Retain small bodies and short or non-multiple bounds in their usual form.
    guard (8 ≤ finish-head-2 && finish-head-2 ≤ 64 && finish ≤ p.code.size &&
      16 ≤ limit && limit ≤ 256 && limit % 8 == 0)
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
  let mut loops := []
  for pc in [:p.code.size] do
    if let some (.step (.cmp .lt (.reg _) (.lit _)) ..) := p.code[pc]? then
      if let some loop := at? p pc then loops := loop :: loops
  return loops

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

open Reference Reference.Machine

/-- The native loop retests the actual current word on every entry and backedge. -/
theorem Loop.header_step (loop : Loop p) (seen : readArg slots (.reg loop.index) = .ok i) :
    advance prog policy ⟨p,loop.head,slots⟩ stack mem =
      .ok (.next ⟨p,if i < loop.limit then loop.head+1 else loop.finish,slots⟩ stack mem) := by
  have literal : readArg slots (.lit loop.limit) = .ok loop.limit := rfl
  have effect : runOp policy slots mem (.cmp .lt (.reg loop.index) (.lit loop.limit)) =
      .ok ⟨Cmp.lt.eval i loop.limit,slots,mem⟩ := by
    simp [runOp,seen,literal,bind,Except.bind,pure,Except.pure]
  by_cases inside : i < loop.limit <;>
    simp [advance,loop.header,effect,Cmp.eval,inside,bind,Except.bind,pure,Except.pure]

/-- Continue reaches the same header with every slot, continuation and byte intact. -/
theorem Loop.back_step (loop : Loop p) :
    advance prog policy ⟨p,loop.finish-1,slots⟩ stack mem =
      .ok (.next ⟨p,loop.head,slots⟩ stack mem) := by
  simp [advance,loop.back,bind,Except.bind,pure,Except.pure]

end Vive.Values.StructuredLoop
