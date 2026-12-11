-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PatternSteps

/-! A complete ascending exchange rotates the incoming value through the live interval.
    The recipe records the exact instructions and their Reference exit frame. -/

namespace Vive.Core.ExchangeRuns

abbrev Advance (cursor : Nat) (x y : Arg) : Prop :=
  (x = .reg cursor ∧ y = .lit 1) ∨ (x = .lit 1 ∧ y = .reg cursor)

/-- A single comparison, exchange and unit advance, with an optional jump
    back to the comparison. The limit survives both writes. -/
structure Loop (p : CheckedProc) (head : Nat) where
  store : Nat
  cursor : Nat
  item : Nat
  limit : Arg
  finish : Nat
  independent : [store,cursor,item].Nodup ∧ limit ≠ .reg store ∧ limit ≠ .reg cursor ∧ limit ≠ .reg item
  path : ∃ body advance back failure no x y,
    p.code[head]? = some (.step (.cmp .lt (.reg cursor) limit) body finish) ∧
    p.code[body]? = some (.step (.exchange store (.reg cursor) item) advance failure) ∧
    p.code[advance]? = some (.step (.bin .add cursor x y) back no) ∧
    Advance cursor x y ∧ p.DirectOrJump back head

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  let ⟨.step (.cmp .lt (.reg cursor) limit) body finish, test⟩ ← p.instruction? head | none
  let ⟨.step (.exchange store (.reg pos) item) advance failure, move⟩ ← p.instruction? body | none
  let ⟨.step (.bin .add dst x y) back no, step⟩ ← p.instruction? advance | none
  let dest := p.followJump back
  if h : cursor = pos ∧ cursor = dst ∧ Advance cursor x y ∧ dest.val = head then
    if live : [store,cursor,item].Nodup ∧ limit ≠ .reg store ∧ limit ≠ .reg cursor ∧ limit ≠ .reg item then
      return ⟨store,cursor,item,limit,finish,live,body,advance,back,failure,no,x,y,
        test,by simpa only [h.1] using move,by simpa only [h.2.1] using step,h.2.2.1,h.2.2.2 ▸ dest.property⟩
  none

end Vive.Core.ExchangeRuns
