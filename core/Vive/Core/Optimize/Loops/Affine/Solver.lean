-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule

/-! Integer elimination discharges the conflict systems of a schedule.
The schedule and its consumers need only the resulting proofs. -/
namespace Vive.Core.Loops.Affine

structure Derived (s : System) where
  row : Inequality
  valid : ∀ x, s.holds x → 0 ≤ row.eval x

def Derived.tighten (r : Derived s) : Derived s :=
  ⟨r.row.tighten,fun x h => r.row.tighten_valid x (r.valid x h)⟩

private def eliminate (s : System) (v : Nat) (p n : Derived s) : Derived s :=
  let u := (n.row.coefficient v).natAbs
  let t := (p.row.coefficient v).natAbs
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

private def search (s : System) (variables budget : Nat) (sparse : Bool) : Except Refusal (PLift (Empty s)) := do
  let seed := s.attach.map fun ⟨r,h⟩ => (⟨r,fun _ feasible => feasible r h⟩ : Derived s).tighten
  let mut rows := if sparse then strongest seed else seed
  let mut order := List.range variables
  let mut remaining := budget
  for _ in [:variables] do
    if let some proof := contradiction rows then return proof
    let cost := fun v =>
      let counts := rows.foldl (fun (ns : Nat × Nat) r =>
        let a := r.row.coefficient v
        (ns.1 + (if a > 0 then 1 else 0), ns.2 + (if a < 0 then 1 else 0))) (0,0)
      counts.1 * counts.2
    let v := if sparse then order.tail.foldl (fun best v => if cost v < cost best then v else best) order.head! else order.head!
    order := order.erase v
    let positive := rows.filter fun r => 0 < r.row.coefficient v
    let negative := rows.filter fun r => r.row.coefficient v < 0
    let pairs := positive.length * negative.length
    if remaining < pairs then throw (.budget "elimination" (budget-remaining+pairs) budget)
    remaining := remaining-pairs
    let mut next := rows.filter fun r => r.row.coefficient v == 0
    let mut present := Std.HashSet.ofList (next.map (·.row))
    for p in positive do
      for n in negative do
        let r := (eliminate s v p n).tighten
        unless present.contains r.row do
          present := present.insert r.row
          next := r :: next
    rows := if sparse then strongest next else next
  (contradiction rows).elim (throw .dependence) pure

/-- Integer tightening participates in both searches. The source-order proof
    has its own allowance and supplies the diagnostic for unresolved pairs. -/
def proveEmpty (s : System) (variables : Nat) (budget := 160) : Except Refusal (PLift (Empty s)) :=
  match search s variables budget false with
  | .ok proof => .ok proof
  | .error reason => match search s variables budget true with
    | .ok proof => .ok proof
    | .error _ => .error reason

def Plan.certify (p : CheckedProc) (r : Region) (kind : Kind) (blockSize : Nat) : Except Refusal (Plan p) :=
  Plan.certifyWith (fun q n => proveEmpty q n) p r kind blockSize

end Vive.Core.Loops.Affine
