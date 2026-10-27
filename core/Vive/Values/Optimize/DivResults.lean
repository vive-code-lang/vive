import Vive.Values.IR

namespace Vive.Values.DivResults

/-- Only division may name this local as a destination. Unknown instruction
    shapes retain both outputs. Formals always remain visible to the caller. -/
def discarded (p : CheckedProc) (slot : Nat) : Bool :=
  p.decl.args.length ≤ slot && p.code.all fun instr =>
    let away := fun a => a != Arg.reg slot
    match instr with
    | .step (.set dst a) .. | .step (.countZeros _ dst a) .. => dst != slot && away a
    | .step (.bin _ dst a b) .. => dst != slot && away a && away b
    | .step (.cmp _ a b) .. | .step (.divmod _ _ a b) .. => away a && away b
    | .step (.select _ dst a b yes no) .. => dst != slot && [a,b,yes,no].all away
    | .step (.scalar dst op) .. => dst != slot && !op.inputs.contains slot
    | .step _ .. => false
    | _ => true

end Vive.Values.DivResults
