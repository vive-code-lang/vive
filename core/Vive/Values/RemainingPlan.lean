import Vive.Values.Remaining.Certificate

/-! Select byte accesses bounded by a checked remaining-length test.
    Facts intersect at joins, including ordinary refusals and loop backedges. -/
namespace Vive.Values.Remaining

open Vive.Values.Remaining (intersect)

private def access : Instr → Option (Nat × Nat × Nat)
  | .step (.byteLoad _ view (.reg i) layout) .. | .step (.byteStore view (.reg i) _ layout) .. =>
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
  unless p.code.any (fun ins => (access ins).any fun (_, _, width) => 1 < width) do return []
  let mut uses := #[]
  let mut subs : Std.HashMap Nat (List (Nat × Nat)) := {}
  let mut measured : Std.HashMap Nat (List Nat) := {}
  let mut links : Std.HashMap Nat (List Nat) := {}
  let mut tests : Std.HashSet (Nat × Nat) := {}
  for pc in [:p.code.size] do
    let ins := p.code[pc]!
    if let some (view,i,w) := access ins then uses := uses.push (pc,view,i,w)
    match ins with
    | .step (.bin .sub rem (.reg n) (.reg i)) .. =>
      subs := subs.insert i ((rem,n) :: subs.getD i [])
    | .step (.len n view) .. => measured := measured.alter view fun prev => n :: prev.getD []
    | .step (.set dst (.reg src)) .. => links := links.alter src fun prev => dst :: prev.getD []
    | .step (.cmp .lt (.reg a) (.reg b)) .. =>
      links := links.alter a fun prev => b :: prev.getD []
      links := links.alter b fun prev => a :: prev.getD []
    | .step (.cmp .le (.lit k) (.reg rem)) .. | .step (.cmp .lt (.reg rem) (.lit k)) .. =>
      tests := tests.insert (rem,k.toNat)
    | _ => pure ()
  if uses.isEmpty || subs.isEmpty || tests.isEmpty then return []
  let mut limits : Std.HashMap Nat (Std.HashSet Nat) := {}
  for (_,view,_,width) in uses do
    if width > 1 && !limits.contains view then
      limits := limits.insert view (reachableLimits links (measured.getD view []) p.decl.slots.length)
  let mut rules : List Rule := []
  for (_,view,i,width) in uses do
    if width > 1 then
      for (rem,n) in subs.getD i [] do
        if (limits[view]?).any (·.contains n) && tests.contains (rem,width) then
          rules := rules.insert ⟨view,i,n,rem,width⟩
  return rules.filterMap fun r => do
    if h : [r.view,r.index,r.limit,r.room].Nodup then
      match closed : Optimize.forward p.code.size {} intersect (r.edges p) with
      | some table =>
        let c : Certificate p := ⟨r,h,table,closed⟩
        guard <| uses.any fun (pc,v,i,w) => c.admits pc v i w
        return c
      | none => none
    else none

end Vive.Values.Remaining
