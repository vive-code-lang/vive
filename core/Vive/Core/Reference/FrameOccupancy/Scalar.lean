-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.FrameOccupancy.Composition

/-- Copies retain the source, so they must never carry owned storage.
    A whole-slot copy also keeps its input origin. -/
def scalarPlace (rs : List Record) (a : Facts) : ScalarInstr → Fact
  | .copy i => a[i]!
  | .project i p => ((selected rs a[i]! p).map Fact.store).getD .unknown
  | .integer op .. => .data (.integer op.dst)
  | .octetOfWord _ => .data .octet
  | .convert _ p _ | .fromBits p _ | .ofWord p _ | .neg p _ | .sqrt p _ | .binary p .. | .fma p .. => .data (.fp p)
  | .boolSet .. | .boolXor .. | .wordOfBool .. | .wordOfOctet .. | .bits .. => .data .word

def refuses : ScalarInstr → Bool
  | .fromBits p (.lit n) => !(n.toNat < 2^p.width)
  | .octetOfWord (.lit n) => !(n.toNat < 256)
  | .fromBits p _ => p.width < 64
  | .integer op .. => op.fn.checked
  | .octetOfWord _ => true
  | _ => false

theorem scalar_refused (ran : scalarResult slots op = .ok none) : refuses op := by
  cases op <;> try rfl
  case integer op _ _ =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    obtain ⟨fn,src,dst⟩ := op
    cases fn <;> first | rfl | simp +decide [IntOp.eval,IntFn.checked,pure,Except.pure] at done
  case fromBits p arg =>
    obtain ⟨n,read,done⟩ := Result.bind_ok ran
    split at done
    · cases done
    rename_i denied
    cases arg with
    | lit v => cases read; simp [refuses,denied]
    | reg i =>
      change decide (p.width < 64) = true
      apply decide_eq_true
      by_cases small : p.width < 64
      · exact small
      exact (denied (Nat.lt_of_lt_of_le n.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))).elim
  case octetOfWord arg =>
    cases arg <;> try rfl
    obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases read
    try dsimp only at done
    split at done
    · cases done
    · rename_i denied; simp [refuses,denied]
  case wordOfOctet =>
    obtain ⟨x,_,bad⟩ := Result.bind_ok ran
    cases x <;> cases bad
  case boolSet => cases ran
  all_goals
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    repeat' obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases done

theorem Matches.scalar (seen : Matches rs args a slots) (valid : Ownership.disposable rs (scalarPlace rs a op))
    (ran : scalarResult slots op = .ok (some x)) : (scalarPlace rs a op).Holds rs args (some x) := by
  cases op
  case copy i =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    exact source_slot read ▸ seen.slot i
  case project i path =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    cases kind : Composition.selected rs a[i]! path <;> simp only [scalarPlace,kind,Option.map_some,Option.getD_some] at valid ⊢
    · contradiction
    · exact Fact.stored (seen.selected kind read)
  all_goals refine ⟨x,rfl,?_⟩
  case integer =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    have ⟨_,_,eq⟩ := Option.map_eq_some.mp (Except.ok.inj done)
    rw [← eq]
    exact Shaped.integer _ _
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
    if Ownership.disposable rs (scalarPlace rs a op) then
      some ⟨a.set! dst (scalarPlace rs a op), if refuses op then some a else none⟩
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
    · exact ⟨_,by simp only [scalar_refused result,if_true],seen⟩
    · exact seen.put dst (seen.scalar ‹_› result)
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
