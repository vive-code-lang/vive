import Vive.Values.ScalarInputs.WordActual

/-! Clang can specialize a private counted loop when its caller supplies the bound. -/
namespace Vive.Values.Native.FixedTripCalls

/-- Select a call when its private worker compares a unit-stride counter with
    a small literal argument. The original checked body and both exits stay
    in the emitted program. Larger bounds can duplicate long copy loops. -/
def selects (caller callee : CheckedProc) (actuals : List Nat) : Bool := Id.run do
  unless callee.decl.isPrivate && callee.decl.foreignSymbol.isNone &&
      caller.decl.name != callee.decl.name do return false
  for pc in [:callee.code.size] do
    let .step (.cmp .lt (.reg counter) (.reg limit)) body exit := callee.code[pc]! | continue
    unless counter != limit && body == pc + 1 && exit > body do continue
    let some actual := actuals[limit]? | continue
    let some (.jump head) := callee.code[exit - 1]? | continue
    unless head == pc do continue
    let some bound := ScalarInputs.wordActual? caller actual | continue
    unless 4 ≤ bound && bound ≤ 8 do continue
    for i in [body:exit - 1] do
      if let .step (.bin .add dst (.reg src) (.lit 1)) .. := callee.code[i]! then
        if dst == counter && src == counter then return true
  return false

end Vive.Values.Native.FixedTripCalls
