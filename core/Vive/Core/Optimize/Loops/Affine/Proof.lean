-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule

namespace Vive.Core.Loops.Affine

structure Point where
  row : Nat
  column : Nat

def Point.before (a b : Point) :=
  a.row < b.row ∨ a.row = b.row ∧ a.column < b.column

def Point.transposedBefore (a b : Point) :=
  a.column < b.column ∨ a.column = b.column ∧ a.row < b.row

def Point.tiledBefore (a b : Point) (width : Nat) :=
  a.row/width < b.row/width ∨ a.row/width = b.row/width ∧
    (a.column/width < b.column/width ∨ a.column/width = b.column/width ∧ a.before b)

private theorem div_mono (ordered : a ≤ b) (width : Nat) : a/width ≤ b/width := by
  cases width with
  | zero => simp
  | succ n =>
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos n)).2
    exact Nat.le_trans (Nat.div_mul_le_self a _) ordered

theorem Point.interchange_reverses {a b : Point} (source : a.before b) (changed : b.transposedBefore a) :
    a.row < b.row ∧ b.column < a.column := by
  unfold before transposedBefore at *; omega

theorem Point.tile_reverses {a b : Point} (source : a.before b) (changed : b.tiledBefore a width) :
    a.row < b.row ∧ b.column < a.column := by
  unfold tiledBefore before at *
  have rows : a.row/width ≤ b.row/width := div_mono (by omega) _
  by_cases cols : a.column ≤ b.column
  · have := div_mono cols width
    omega
  · omega

private def bounded (cap : Option Nat) (i : Nat) := ∀ n, cap = some n → i < n

def Caps.admits (caps : Caps) (p : Point) :=
  bounded caps.rows p.row ∧ bounded caps.columns p.column

def Address.origin (a : Address) (symbols : Nat → Nat) := a.base.elim 0 symbols

def Address.offsetAt (a : Address) (p : Point) (symbols : Nat → Nat) :=
  a.atPoint p.row p.column (a.origin symbols)

/-- Assign the four source coordinates, their floor quotients, and the two
    actual frame origins to the dependence solver's variables. -/
private def witness (x y : Address) (a b : Point) (symbols : Nat → Nat) : Nat → Int
  | 0 => a.row | 1 => a.column | 2 => b.row | 3 => b.column
  | 4 => a.row/x.rowDivisor | 5 => a.column/x.columnDivisor
  | 6 => b.row/y.rowDivisor | 7 => b.column/y.columnDivisor
  | 8 => x.origin symbols | 9 => y.origin symbols
  | _ => 0

private theorem holds_append {a b : System} :
    (a ++ b).holds v ↔ a.holds v ∧ b.holds v := by
  simp only [System.holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun r hr => h r (.inl hr),fun r hr => h r (.inr hr)⟩
  · rintro ⟨ha,hb⟩ r (hr | hr)
    · exact ha r hr
    · exact hb r hr

private theorem extent_valid (cap : Option Nat) (i j : Nat) (v : Nat → Int)
    (vi : v i = (a : Nat)) (vj : v j = (b : Nat)) (ha : bounded cap a) (hb : bounded cap b) :
    (Conflict.extent cap i j).holds v := by
  cases cap with
  | none =>
    intro r member
    simp [Conflict.extent] at member
    rcases member with rfl | rfl <;> simp [vi,vj]
  | some n =>
    have ia := ha n rfl; have jb := hb n rfl
    intro r member
    simp [Conflict.extent] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      simp [Inequality.eval_add,Inequality.eval_scale,vi,vj] <;> omega

private theorem axis_value (i d n : Nat) (v : Nat → Int) (coord : v i = n)
    (quot : v (i+4) = (n/d : Nat)) : (Conflict.axis i d).eval v = (n/d : Nat) := by
  by_cases one : d = 1
  · simp [Conflict.axis,one,coord]
  · simp [Conflict.axis,one,quot]

private theorem quotient_valid (i d n : Nat) (v : Nat → Int) (positive : 0 < d)
    (coord : v i = n) (quot : v (i+4) = (n/d : Nat)) :
    (Conflict.quotient i d).holds v := by
  by_cases one : d = 1
  · simp [Conflict.quotient,one,System.holds]
  have split : ((n%d : Nat) : Int) + (d : Int) * (n/d : Nat) = n := by
    simpa only [Int.natCast_add,Int.natCast_mul] using congrArg Int.ofNat (Nat.mod_add_div n d)
  have less := Nat.mod_lt n positive
  intro r member
  simp [Conflict.quotient,one] at member
  rcases member with rfl | rfl <;>
    simp [Inequality.eval_add,Inequality.eval_scale,coord,quot,Int.neg_mul] <;> omega

private theorem address_value (address : Address) (row col i base origin : Nat) (keep : Bool)
    (v : Nat → Int) (r : v i = row) (c : v (i+1) = col)
    (rq : v (i+4) = (row/address.rowDivisor : Nat))
    (cq : v (i+1+4) = (col/address.columnDivisor : Nat))
    (held : v base = origin) :
    (Conflict.address address i base keep).eval v =
      (address.atPoint row col (if keep && address.base.isSome then origin else 0) : Int) := by
  have rowValue := axis_value i address.rowDivisor row v r rq
  have colValue := axis_value (i+1) address.columnDivisor col v c cq
  unfold Conflict.address
  split <;> simp_all only [Inequality.eval_add,Inequality.eval_scale,Inequality.eval_coordinate,
    Inequality.eval_literal,Address.atPoint,Int.natCast_add,Int.natCast_mul] <;> omega

/-- Any physically overlapping reversed pair inside the guarded domain
    satisfies the *actual* projected system, including floor-divided axes.
    An accepted emptiness proof therefore rules out that memory dependence. -/
theorem conflict_holds (kind : Kind) (caps : Caps) (left right : Access) (a b : Point)
    (symbols : Nat → Nat) (ca : caps.admits a) (cb : caps.admits b)
    (positive : 0 < left.address.rowDivisor ∧ 0 < left.address.columnDivisor ∧
      0 < right.address.rowDivisor ∧ 0 < right.address.columnDivisor)
    (earlier : kind ≠ .fusion → a.row < b.row) (later : b.column < a.column)
    (overlap : left.address.offsetAt a symbols < right.address.offsetAt b symbols + right.width ∧
      right.address.offsetAt b symbols < left.address.offsetAt a symbols + left.width) :
    ∃ v, (conflictSystem kind caps left right).holds v := by
  let x := left.address
  let y := right.address
  let v := witness x y a b symbols
  refine ⟨v,?_⟩
  unfold conflictSystem
  simp only [holds_append]
  have extR := extent_valid caps.rows 0 2 v (a := a.row) (b := b.row) rfl rfl ca.1 cb.1
  have extC := extent_valid caps.columns 1 3 v (a := a.column) (b := b.column) rfl rfl ca.2 cb.2
  have q0 := quotient_valid 0 x.rowDivisor a.row v positive.1 rfl rfl
  have q1 := quotient_valid 1 x.columnDivisor a.column v positive.2.1 rfl rfl
  have q2 := quotient_valid 2 y.rowDivisor b.row v positive.2.2.1 rfl rfl
  have q3 := quotient_valid 3 y.columnDivisor b.column v positive.2.2.2 rfl rfl
  refine ⟨⟨⟨⟨⟨⟨⟨extR,extC⟩,?_⟩,q0⟩,q1⟩,q2⟩,q3⟩,?_⟩
  · intro r member
    cases kind with
    | fusion =>
      change r ∈ [Conflict.before 3 1] at member
      simp only [List.mem_singleton] at member
      subst r
      simp [Conflict.before,Inequality.eval_add,Inequality.eval_scale,v,witness]
      omega
    | strip | interchange | tile =>
      have row := earlier (by intro h; cases h)
      change r ∈ [Conflict.before 0 2,Conflict.before 3 1] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl <;>
        simp [Conflict.before,Inequality.eval_add,Inequality.eval_scale,v,witness] <;> omega
  · let distinct := x.base != y.base
    have ax := address_value x a.row a.column 0 8 (x.origin symbols) distinct v rfl rfl rfl rfl rfl
    have ay := address_value y b.row b.column 2 9 (y.origin symbols) distinct v rfl rfl rfl rfl rfl
    have delta : (Conflict.address x 0 8 distinct).eval v - (Conflict.address y 2 9 distinct).eval v =
        (x.offsetAt a symbols : Int) - y.offsetAt b symbols := by
      rw [ax,ay]
      unfold Address.offsetAt Address.atPoint
      by_cases same : x.base = y.base
      · have eqOrigin : x.origin symbols = y.origin symbols := by simp [Address.origin,same]
        simp [distinct,same,Int.natCast_add,Int.natCast_mul,eqOrigin]; omega
      · have keep : distinct = true := by simp [distinct,same]
        simp only [keep,Bool.true_and,Int.natCast_add,Int.natCast_mul]
        cases h : x.base <;> cases j : y.base <;> simp [Address.origin,h,j] <;> omega
    dsimp only [x,y,distinct] at delta
    intro r member
    simp at member
    rcases member with rfl | rfl <;>
      simp only [Inequality.eval_add,Inequality.eval_scale,Inequality.eval_literal] <;> omega

/-- Certified non-overlap of the physical, half-open access intervals. The
    caller proves dimension guards and supplies the two actual statement sites.
    Interchange and tile reversal above, or the producer/consumer order in
    fusion, supplies the ordering hypotheses. -/
theorem Plan.reversed_disjoint (plan : Plan proc) (left right : Access) (a b : Point)
    (symbols : Nat → Nat) (changed : (plan.kind == .strip) = false)
    (fromLeft : left ∈ plan.stages[0]!.accesses.toList)
    (fromRight : right ∈ (if plan.kind == .fusion then plan.stages[1]!.accesses
      else plan.stages[0]!.accesses).toList)
    (same : left.view = right.view) (write : (left.write || right.write) = true)
    (ca : plan.caps.admits a) (cb : plan.caps.admits b)
    (positive : 0 < left.address.rowDivisor ∧ 0 < left.address.columnDivisor ∧
      0 < right.address.rowDivisor ∧ 0 < right.address.columnDivisor)
    (earlier : plan.kind ≠ .fusion → a.row < b.row) (later : b.column < a.column) :
    left.address.offsetAt a symbols + left.width ≤ right.address.offsetAt b symbols ∨
    right.address.offsetAt b symbols + right.width ≤ left.address.offsetAt a symbols := by
  have empty := plan.legality _ (plan.toRegion.problem_for _ changed fromLeft fromRight same write)
  by_cases before : left.address.offsetAt a symbols + left.width ≤ right.address.offsetAt b symbols
  · exact .inl before
  · right
    apply Classical.byContradiction
    intro after
    have collision := conflict_holds plan.kind plan.caps left right a b symbols ca cb positive
      earlier later ⟨Nat.lt_of_not_ge after,Nat.lt_of_not_ge before⟩
    obtain ⟨v,valid⟩ := collision
    exact empty.excludes v valid

end Vive.Core.Loops.Affine
