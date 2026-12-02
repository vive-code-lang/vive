-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Projection

namespace Vive.Core.Reference.FrameOccupancy.Composition

/-- A scalar instruction that can copy a value must read a scalar place. -/
def scalarPlace (rs : List Record) (a : Facts) : ScalarInstr → Bool
  | .copy i => decide (a[i]!.fits .scalar)
  | .project i p => selected rs a[i]! p == some .scalar
  | _ => true

theorem Matches.scalar (seen : Matches rs args a slots) (valid : scalarPlace rs a op)
    (ran : scalarResult slots op = .ok (some x)) : Shaped rs .scalar x := by
  cases op
  case copy =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    exact seen.value (of_decide_eq_true valid) read
  case project =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    exact seen.selected (beq_iff_eq.mp valid) read
  case integer =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    have ⟨_,_,eq⟩ := Option.map_eq_some.mp (Except.ok.inj done)
    rw [← eq]
    unfold integerValue
    split <;> constructor
  case boolSet => cases ran; exact .word
  case wordOfOctet =>
    obtain ⟨v,_,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    exact .word
  case octetOfWord | fromBits =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    try dsimp only at done
    split at done <;> cases done
    constructor
  all_goals
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    repeat' obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases done
    constructor

def projection (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .borrow dst src path => do
    let .reference ty := typed dst | none
    if selected rs a[src]! path = some (layout rs ty) then
      return {yes := a.set! dst (a[src]!.borrow (.reference ty))}
    none
  | .borrowCell dst src _ => do
    let .reference ty := typed dst | none
    if residentOf rs a[src]! ty then
      return ⟨a.set! dst (a[src]!.borrow (.reference ty)),some a⟩
    none
  | .scalar dst op =>
    if scalarPlace rs a op then
      some ⟨a.set! dst (.data .scalar), if op matches .project .. | .copy _ | .wordOfOctet _ then none else some a⟩
    else none
  | _ => none

theorem projection_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : projection records a typed op = some edges) :
    edges.observed records args out := by
  cases op <;> try contradiction
  case scalar dst fn =>
    simp only [projection] at known
    split at known <;> cases known
    obtain ⟨v,result,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    · cases fn <;> try exact ⟨_,rfl,seen⟩
      all_goals
        obtain ⟨x,_,bad⟩ := Result.bind_ok result
        first | cases bad | cases x <;> cases bad
    · exact seen.put dst (Fact.stored (seen.scalar ‹_› result))
  case borrow dst src path =>
    simp only [projection] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    obtain ⟨root,fromSlot,projected⟩ := place_read read
    cases done
    exact seen.put dst (Fact.project (fromSlot ▸ seen.slot src) projected (.reference (seen.selected ‹_› read)))
  case borrowCell dst src index =>
    simp only [projection] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨ok,slots⟩ | ⟨root,_,_,fromSlot,projected,ok,slots⟩ := resident_read ran <;>
      simp only [Edges.observed,ok,slots]
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst (Fact.project (fromSlot ▸ seen.slot src) (.cell projected)
        (.reference (seen.residentOf ‹_› fromSlot projected)))

end Vive.Core.Reference.FrameOccupancy.Composition
