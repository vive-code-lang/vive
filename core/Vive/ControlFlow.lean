namespace Vive.ControlFlow

/-- Mark each block reachable from entry zero in the supplied successor graph.
    An edge outside the procedure returns its invalid target. -/
def reachable (size : Nat) (successors : Nat → List Nat) : Except Nat (Array Bool) := do
  let mut live := Array.replicate size false
  let mut pending := [0]
  while true do
    let pc :: rest := pending | break
    pending := rest
    let some seen := live[pc]? | throw pc
    unless seen do
      live := live.set! pc true
      pending := successors pc ++ pending
  return live

end Vive.ControlFlow
