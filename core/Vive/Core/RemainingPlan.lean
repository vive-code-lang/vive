import Vive.Core.Remaining.Certificate

/-! Select byte accesses bounded by a checked remaining-length test.
    Facts intersect at joins, including ordinary refusals and loop backedges. -/
namespace Vive.Core.Remaining

open Vive.Core.Remaining (intersect)

private def access : Instr → Option (Nat × Nat × Nat)
  | .step (.byteLoad _ view (.reg i) layout) .. | .step (.byteStore view (.reg i) _ layout) ..
  | .step (.octetLoad _ view (.reg i) layout) .. =>
    some (view,i,layout.bytes)
  | _ => none

/-- Discovery ignores control flow and invalidation. Every supported way to
    inherit a measured bound adds an edge; only the certificate can admit use. -/
private def reachableLimits (links : Std.HashMap Nat (List Nat)) (seeds : List Nat)
    (slots : Nat) : Std.HashSet Nat := Id.run do
  let mut reached : Std.HashSet Nat := {}
  let mut pending := []
  for seed in seeds do
    unless reached.contains seed do
      reached := reached.insert seed
      pending := seed :: pending
  -- Checked registers are slots, and each enters the worklist only once.
  for _ in [:slots] do
    let next :: rest := pending | break
    pending := rest
    for dest in links.getD next [] do
      unless reached.contains dest do
        reached := reached.insert dest
        pending := dest :: pending
  return reached

def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut uses : Std.HashMap (Nat × Nat) (List (Nat × Nat)) := {}
  let mut subs : Std.HashMap Nat (Std.HashSet (Nat × Nat)) := {}
  let mut measured : Std.HashMap Nat (List Nat) := {}
  let mut links : Std.HashMap Nat (List Nat) := {}
  let mut tests : Std.HashMap Nat Nat := {}
  unless p.code.any (fun ins => ins matches .step (.bin .sub _ (.reg _) (.reg _)) ..) &&
         p.code.any (fun ins => (access ins).isSome) do return []
  for pc in [:p.code.size] do
    let ins := p.code[pc]!
    if let some (view,i,w) := access ins then
      uses := uses.alter (view,i) fun prev => (pc,w) :: prev.getD []
    match ins with
    | .step (.bin .sub rem (.reg n) (.reg i)) .. =>
      subs := subs.alter i fun prev => (prev.getD {}).insert (rem,n)
    | .step (.len n view) .. => measured := measured.alter view fun prev => n :: prev.getD []
    | .step (.set dst (.reg src)) .. => links := links.alter src fun prev => dst :: prev.getD []
    | .step (.cmp _ (.reg a) (.reg b)) .. =>
      links := links.alter a fun prev => b :: prev.getD []
      links := links.alter b fun prev => a :: prev.getD []
    | .step (.cmp cmp a b) .. =>
      let candidate := match a, b with
        | .lit k, .reg slot => some (slot,k,true)
        | .reg slot, .lit k => some (slot,k,false)
        | _, _ => none
      if let some (slot,k,left) := candidate then
        let lower := fun taken => (if left then (cmp.edge taken).flip else cmp.edge taken).lowerBound k.toNat
        let bound := max (lower true) (lower false)
        tests := tests.alter slot fun prev => max (prev.getD 0) bound
    | _ => pure ()
  if subs.isEmpty || tests.isEmpty || measured.isEmpty then return []
  let mut limits : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut plans := []
  for ((view,i),sites) in uses.toList do
    let some differences := subs[i]? | continue
    let some seeds := measured[view]? | continue
    unless limits.contains view do
      limits := limits.insert view (reachableLimits links seeds p.decl.slots.length)
    for (rem,n) in differences do
      let r : Rule := ⟨view,i,n,rem⟩
      unless (limits.get! view).contains n && sites.any (fun (_,w) => w ≤ tests.getD rem 0) do continue
      if h : [view,i,n,rem].Nodup then
        match closed : r.solve p with
        | some table =>
          let c : Certificate p := ⟨r,h,table,closed⟩
          if sites.any (fun (pc,w) => c.admits pc view i w) then plans := c :: plans
        | none => pure ()
  return plans

end Vive.Core.Remaining
