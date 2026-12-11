-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule

/-! Integer elimination discharges the conflict systems of a schedule.
The schedule and its consumers need only the resulting proofs. -/
namespace Vive.Core.Loops.Affine

structure Derived (s : System) where
  row : Inequality
  valid : ∀ x, s.holds x → 0 ≤ row.eval x

def Derived.tighten (r : Derived s) : Derived s :=
  if r.row.constant == 0 then r
  else ⟨r.row.tighten,fun x h => r.row.tighten_valid x (r.valid x h)⟩

private def eliminate (p n : Derived s) (t u : Nat) : Derived s :=
  ⟨(p.row.scale (Int.ofNat u)).add (n.row.scale (Int.ofNat t)), fun x h => by
    rw [Inequality.eval_add,Inequality.eval_scale,Inequality.eval_scale]
    exact Int.add_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _) (p.valid x h))
      (Int.mul_nonneg (Int.ofNat_zero_le _) (n.valid x h))⟩

private def contradiction (rows : List (Derived s)) : Option (PLift (Empty s)) := do
  for r in rows do
    if negative : r.row.constant < 0 then
      if zeros : r.row.coefficients.all (· == 0) = true then
        return ⟨⟨fun x h => r.row.impossible zeros negative x (r.valid x h)⟩⟩
  none

/-- Equal left-hand sides constrain the same integer. Retain the strongest
    row and its original derivation. -/
private def strongest (rows : List (Derived s)) : List (Derived s) := Id.run do
  let mut kept : Std.HashMap (List Int) (Derived s) := {}
  for r in rows do
    if (kept[r.row.coefficients]?).all (r.row.constant < ·.row.constant) then
      kept := kept.insert r.row.coefficients r
  return kept.toList.map Prod.snd

/-- Elimination uses each sign and magnitude for every opposite row.
    Classify the column once, preserving source order within each list. -/
private structure Column (s : System) where
  positive : List (Nat × Derived s) := []
  negative : List (Nat × Derived s) := []
  zero : List (Derived s) := []

private def Column.partition (rows : List (Derived s)) (v : Nat) : Column s :=
  rows.foldr (fun r col =>
    let k := r.row.coefficient v
    if k > 0 then {col with positive := (k.natAbs,r) :: col.positive}
    else if k < 0 then {col with negative := (k.natAbs,r) :: col.negative}
    else {col with zero := r :: col.zero}) {}

/-- Keep the first minimum in source order. A one-sided column needs
    no combinations, so no later variable can improve on its cost. -/
private def sparsePivot (rows : List (Derived s)) (order : List Nat) : Nat := Id.run do
  let cost := fun v =>
    let counts := rows.foldl (fun (ns : Nat × Nat) r =>
      let a := r.row.coefficient v
      (ns.1 + (if a > 0 then 1 else 0), ns.2 + (if a < 0 then 1 else 0))) (0,0)
    counts.1 * counts.2
  let mut best := order.head!
  let mut lowest := cost best
  for v in order.tail do
    if lowest == 0 then break
    let n := cost v
    if n < lowest then
      lowest := n
      best := v
  return best

private def search (seed : List (Derived s)) (variables budget : Nat)
    (sparse : Bool) : Except Refusal (PLift (Empty s)) := do
  let mut rows := if sparse then strongest seed else seed
  let mut order := List.range variables
  let mut remaining := budget
  for _ in [:variables] do
    if let some proof := contradiction rows then return proof
    let v := if sparse then sparsePivot rows order else order.head!
    order := order.erase v
    let col := Column.partition rows v
    let pairs := col.positive.length * col.negative.length
    if remaining < pairs then throw (.budget "elimination" (budget-remaining+pairs) budget)
    if pairs == 0 then
      rows := col.zero
      continue
    remaining := remaining-pairs
    let mut next := col.zero
    let mut present := Std.HashSet.ofList (next.map (·.row))
    for (t,p) in col.positive do
      for (u,n) in col.negative do
        let r := (eliminate p n t u).tighten
        unless present.contains r.row do
          present := present.insert r.row
          next := r :: next
    rows := if sparse then strongest next else next
  (contradiction rows).elim (throw .dependence) pure

/-- Integer tightening participates in both searches. The source-order proof
    has its own allowance and supplies the diagnostic for unresolved pairs. -/
def proveEmpty (s : System) (variables : Nat) (budget := 160) : Except Refusal (PLift (Empty s)) :=
  let seed := s.attach.map fun ⟨r,h⟩ => (⟨r,fun _ feasible => feasible r h⟩ : Derived s).tighten
  match search seed variables budget false with
  | .ok proof => .ok proof
  | .error reason => match search seed variables budget true with
    | .ok proof => .ok proof
    | .error _ => .error reason

def Plan.certify (p : CheckedProc) (r : Region) (kind : Kind) (blockSize : Nat) : Except Refusal (Plan p) :=
  Plan.certifyWith (fun q n => proveEmpty q n) p r kind blockSize

end Vive.Core.Loops.Affine
