-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Loops.Affine

/-- An integer inequality in the form `constant + coefficients · point ≥ 0`.
    Missing trailing coefficients are zero. -/
structure Inequality where
  constant : Int
  coefficients : List Int
  deriving BEq, Hashable, Repr, Inhabited

namespace Inequality

private def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | a :: as, x => a * x 0 + dot as (fun i => x (i+1))

def eval (r : Inequality) (x : Nat → Int) := r.constant + dot r.coefficients x
def coefficient (r : Inequality) (v : Nat) := r.coefficients[v]?.getD 0

def literal (value : Int) : Inequality := ⟨value, []⟩

def coordinate (i : Nat) : Inequality := ⟨0, List.replicate i 0 ++ [1]⟩

@[simp] theorem eval_literal (value : Int) (x : Nat → Int) :
    (literal value).eval x = value := by simp [literal, eval, dot]

private theorem dot_variable (i : Nat) (x : Nat → Int) :
    dot (List.replicate i 0 ++ [1]) x = x i := by
  induction i generalizing x with
  | zero => simp [dot]
  | succ i ih => simp [List.replicate_succ, dot, ih]

@[simp] theorem eval_coordinate (i : Nat) (x : Nat → Int) :
    (coordinate i).eval x = x i := by simp [coordinate, eval, dot_variable]

private def addCoeffs : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: addCoeffs as bs

def add (a b : Inequality) : Inequality :=
  ⟨a.constant+b.constant, addCoeffs a.coefficients b.coefficients⟩

def scale (k : Int) (r : Inequality) : Inequality :=
  ⟨k*r.constant, r.coefficients.map (k*·)⟩

private theorem dot_add (a b : List Int) (x : Nat → Int) :
    dot (addCoeffs a b) x = dot a x + dot b x := by
  induction a generalizing b x with
  | nil => simp [dot,addCoeffs]
  | cons a as ih =>
    cases b with
    | nil => simp [dot,addCoeffs]
    | cons b bs => simp only [addCoeffs,dot,Int.add_mul,ih]; omega

private theorem dot_scale (k : Int) (a : List Int) (x : Nat → Int) :
    dot (a.map (k*·)) x = k * dot a x := by
  induction a generalizing x with
  | nil => simp [dot]
  | cons a as ih => simp [dot,ih,Int.mul_add,Int.mul_assoc]

theorem eval_add (a b : Inequality) (x : Nat → Int) :
    (a.add b).eval x = a.eval x + b.eval x := by
  simp only [eval,add,dot_add]; omega

theorem eval_scale (k : Int) (r : Inequality) (x : Nat → Int) :
    (r.scale k).eval x = k * r.eval x := by simp [eval,scale,dot_scale,Int.mul_add]

private def coefficientGcd : List Int → Nat
  | [] => 0
  | a :: rest => Int.gcd a (coefficientGcd rest)

private theorem gcd_dvd_dot (cs : List Int) (point : Nat → Int) :
    (coefficientGcd cs : Int) ∣ dot cs point := by
  induction cs generalizing point with
  | nil => simp [coefficientGcd,dot]
  | cons a rest ih =>
    apply Int.dvd_add
    · exact Int.dvd_trans Int.gcd_dvd_left (Int.dvd_mul_right a _)
    · exact Int.dvd_trans Int.gcd_dvd_right (ih (fun i => point (i+1)))

/-- On integer points the variable part is a multiple of the coefficient
    gcd. Round the constant down to the same lattice before eliminating
    variables, so parity conflicts can be proved without searching points. -/
def tighten (r : Inequality) : Inequality :=
  let g := coefficientGcd r.coefficients
  if g ≤ 1 then r else {r with constant := r.constant - r.constant % (g : Int)}

theorem tighten_valid (r : Inequality) (point : Nat → Int) (valid : 0 ≤ r.eval point) :
    0 ≤ r.tighten.eval point := by
  simp only [tighten]
  split
  · exact valid
  · rename_i h
    let g : Int := coefficientGcd r.coefficients
    have positive : 0 < g := by dsimp [g]; omega
    have divisible : dot r.coefficients point % g = 0 :=
      Int.emod_eq_zero_of_dvd (gcd_dvd_dot _ _)
    have remainder : r.eval point % g = r.constant % g := by
      rw [eval,Int.add_emod,divisible,Int.add_zero,Int.emod_emod]
    have nonnegative := Int.mul_nonneg (Int.le_of_lt positive) (Int.ediv_nonneg valid (Int.le_of_lt positive))
    have split := Int.emod_add_ediv (r.eval point) g
    rw [remainder] at split
    change 0 ≤ r.constant - r.constant % g + dot r.coefficients point
    unfold eval at split nonnegative
    omega

private theorem dot_zeros (a : List Int) (zeros : a.all (· == 0) = true) (x : Nat → Int) :
    dot a x = 0 := by
  induction a generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at zeros
    simp [dot,zeros.1,ih zeros.2]

theorem impossible (r : Inequality) (zeros : r.coefficients.all (· == 0) = true)
    (negative : r.constant < 0) (x : Nat → Int) : ¬ 0 ≤ r.eval x := by
  simp [eval,dot_zeros _ zeros,negative]

end Inequality

abbrev System := List Inequality
def System.holds (s : System) (point : Nat → Int) := ∀ r ∈ s, 0 ≤ r.eval point

structure Derived (s : System) where
  row : Inequality
  valid : ∀ x, s.holds x → 0 ≤ row.eval x

def Derived.tighten (r : Derived s) : Derived s :=
  ⟨r.row.tighten,fun x h => r.row.tighten_valid x (r.valid x h)⟩

structure Empty (s : System) : Prop where
  excludes : ∀ x, ¬ s.holds x

inductive Refusal where
  | dependence
  | geometry
  | budget (work : String) (requested limit : Nat)

def Refusal.message (dependence : String) : Refusal → String
  | .dependence => dependence
  | .geometry => "the guarded domain is empty or its arithmetic exceeds the checked word range"
  | .budget work requested limit => s!"affine {work} budget exceeded ({requested} > {limit})"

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

end Vive.Core.Loops.Affine
