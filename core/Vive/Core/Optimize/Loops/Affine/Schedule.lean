-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.Loops.Affine.Constraints
import Vive.Core.Optimize.Loops.Affine.Domain

namespace Vive.Core.Loops.Affine

/-- The two coordinates whose order can change. Other axes retain source
    order and contribute a conservative interval to each projected access. -/
structure Address where
  row : Nat := 0
  column : Nat := 0
  offset : Nat := 0
  rowDivisor : Nat := 1
  columnDivisor : Nat := 1
  base : Option Nat := none
  deriving BEq, Repr, Inhabited

def Address.atPoint (a : Address) (i j : Nat) (origin := 0) :=
  origin + a.row*(i/a.rowDivisor) + a.column*(j/a.columnDivisor) + a.offset

structure Access where
  view : Nat
  address : Address
  width : Nat
  write : Bool
  deriving BEq, Repr, Inhabited

/-- Keep a scheduled coordinate exact. Each other coordinate expands the
    access by its guarded maximum displacement. A selected coordinate has
    one quotient in the dependence system. -/
def Access.projectTerm? (dimensions : Array Dimension) (hasRow : Bool) (a : Access) (t : Term) : Option Access := do
  guard (t.divisor > 0)
  if hasRow && t.axis == 0 then
    guard (a.address.row == 0)
    return {a with address := {a.address with row := t.scale, rowDivisor := t.divisor}}
  if t.axis == (if hasRow then 1 else 0) then
    guard (a.address.column == 0)
    return {a with address := {a.address with column := t.scale, columnDivisor := t.divisor}}
  let count ← (← dimensions[t.axis]?).maximum
  return {a with width := a.width + t.scale * ((count-1)/t.divisor)}

/-- The footprint of an ordered inner axis encloses every access made
    while that axis executes inside a scheduled point. -/
def Relation.project? (r : Relation) (dimensions : Array Dimension) (hasRow : Bool) : Option Access :=
  r.index.terms.foldlM (Access.projectTerm? dimensions hasRow)
    ⟨r.view,{offset := r.index.offset,base := r.index.base},r.width,r.write⟩

inductive Kind where
  | strip | interchange | tile | fusion
  deriving BEq, Repr, Inhabited

def Kind.name : Kind → String
  | .strip => "ordered"
  | .interchange => "interchange"
  | .tile => "tile"
  | .fusion => "fusion"

/-- Constant upper bounds on the iteration counts, either true of the checked
    inputs or tested by the version's guard. -/
structure Caps where
  rows : Option Nat := none
  columns : Option Nat := none
  deriving BEq, Repr, Inhabited

namespace Conflict

open Inequality

def extent (cap : Option Nat) (i j : Nat) : System :=
  let a := coordinate i
  let b := coordinate j
  match cap with
  | none => [a,b]
  | some n =>
    let maximum := literal (Int.ofNat n - 1)
    [a,b,maximum.add (a.scale (-1)), maximum.add (b.scale (-1))]

def axis (i d : Nat) := coordinate (if d == 1 then i else i+4)

def quotient (i d : Nat) : System :=
  if d == 1 then [] else
    let remainder := (coordinate i).add ((coordinate (i+4)).scale (-Int.ofNat d))
    [remainder,(literal (Int.ofNat d - 1)).add (remainder.scale (-1))]

def address (a : Address) (i base : Nat) (keepBase : Bool) : Inequality :=
  let cells := (literal a.offset).add (((axis i a.rowDivisor).scale a.row).add
    ((axis (i+1) a.columnDivisor).scale a.column))
  if keepBase && a.base.isSome then cells.add (coordinate base) else cells

def before (i j : Nat) : Inequality :=
  ((coordinate j).add ((coordinate i).scale (-1))).add (literal (-1))

end Conflict

/-- A reversal under interchange or rectangular tiling has an earlier row
    and a later column. Sibling fusion reverses a producer/consumer pair
    only when the producer's column is later than the consumer's. -/
def conflictSystem (kind : Kind) (caps : Caps) (a b : Access) : System :=
  let x := a.address
  let y := b.address
  let distinct := x.base != y.base
  let delta := (Conflict.address x 0 8 distinct).add ((Conflict.address y 2 9 distinct).scale (-1))
  let overlap := [delta.add (.literal (Int.ofNat a.width - 1)),
    (delta.scale (-1)).add (.literal (Int.ofNat b.width - 1))]
  Conflict.extent caps.rows 0 2 ++ Conflict.extent caps.columns 1 3 ++
    (if kind == .fusion then [Conflict.before 3 1] else [Conflict.before 0 2,Conflict.before 3 1]) ++
    Conflict.quotient 0 x.rowDivisor ++ Conflict.quotient 1 x.columnDivisor ++
    Conflict.quotient 2 y.rowDivisor ++ Conflict.quotient 3 y.columnDivisor ++ overlap

private def pairs (as bs : Array Access) : List (Access × Access) :=
  let others := bs.toList
  as.toList.flatMap fun a => others.filterMap fun b =>
    if a.view == b.view && (a.write || b.write) then some (a,b) else none

/-- The source operations to execute at one point. Prefix operations execute
    at the row coordinate before the column counter is bound. -/
structure Stage where
  origin : Nat
  row : Option Nat
  column : Nat
  beforeColumn : Array Nat := #[]
  body : Array Nat
  accesses : Array Access
  /-- Source-order code for axes below the scheduled pair. An empty program
      denotes a straight-line point using `body`. -/
  actions : List Action := []
  relations : Array Relation := #[]
  dimensions : Array Dimension := #[]
  copiesElement : Bool := false
  deriving Inhabited

structure Region where
  entry : Nat
  exit : Nat
  members : Array Nat
  rows : Arg
  columns : Arg
  caps : Caps
  stages : Array Stage
  /-- Pairwise disjointness tests for distinct, possibly overlapping views. -/
  disjoint : List (Nat × Nat) := []
  /-- Entry values fixed during symbolic projection. -/
  constants : List (Nat × UInt64) := []
  deriving Inhabited

structure FusionAssessment where
  nextHeader : Nat
  projection : Region
  legal : Bool
  reason : String

/-- Opt-in scheduling diagnostics can also establish legality for a nest
    whose current traversal is already contiguous. Ordinary compilation
    skips the dependence solve when the cost decision keeps source order. -/
structure Assessment where
  header : Nat
  projection : Option Region := none
  legalInterchange : Bool := false
  legalTile : Bool := false
  preferred : Option Kind := none
  reason : String := ""
  fusion : Option FusionAssessment := none

def Region.dimensions (r : Region) := r.stages[0]!.dimensions

def Region.problems (r : Region) (kind : Kind) : List System :=
  if kind == .strip then [] else
  let left := r.stages[0]!.accesses
  let right := if kind == .fusion then r.stages[1]!.accesses else left
  (pairs left right).map fun (a,b) => conflictSystem kind r.caps a b

theorem Region.problem_for (r : Region) (kind : Kind) (changed : (kind == .strip) = false)
    (left : a ∈ r.stages[0]!.accesses.toList)
    (right : b ∈ (if kind == .fusion then r.stages[1]!.accesses else r.stages[0]!.accesses).toList)
    (same : a.view = b.view) (write : (a.write || b.write) = true) :
    conflictSystem kind r.caps a b ∈ r.problems kind := by
  simp only [problems,changed,Bool.false_eq_true,if_false,List.mem_map]
  refine ⟨(a,b),?_,rfl⟩
  simp only [pairs,List.mem_flatMap,List.mem_filterMap]
  exact ⟨a,left,b,right,by simp [same,write]⟩

/-- Discharge one system at a time. The conjunction is proof-erased, so
    constructing a schedule never retains all pairwise conflict systems. -/
private def certifyEach {P : α → Prop} (xs : List α)
    (check : (x : α) → Except Refusal (PLift (P x))) : Except Refusal (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x :: rest =>
    let first ← check x
    let tail ← certifyEach rest check
    return ⟨by
      intro y mem
      rcases List.mem_cons.mp mem with same | later
      · exact same ▸ first.down
      · exact tail.down y later⟩

private def certifyProblems (r : Region) (kind : Kind) :
    Except Refusal (PLift (∀ q ∈ r.problems kind, Empty q)) := do
  if strip : kind == .strip then return ⟨by simp [Region.problems,strip]⟩
  else
    let left := r.stages[0]!.accesses
    let right := if kind == .fusion then r.stages[1]!.accesses else left
    let proofs ← certifyEach left.toList (P := fun a => ∀ b ∈ right.toList,
      (a.view == b.view && (a.write || b.write)) = true → Empty (conflictSystem kind r.caps a b)) fun a =>
      certifyEach right.toList fun b => do
        if h : a.view == b.view && (a.write || b.write) then
          let proof ← proveEmpty (conflictSystem kind r.caps a b) 10
          return ⟨fun _ => proof.down⟩
        else return ⟨fun hit => False.elim (h hit)⟩
    return ⟨by
      intro q member
      rw [Region.problems,if_neg strip] at member
      obtain ⟨pair,inPairs,rfl⟩ := List.mem_map.mp member
      obtain ⟨x,l,sub⟩ := List.mem_flatMap.mp inPairs
      obtain ⟨y,rr,valid⟩ := List.mem_filterMap.mp sub
      split at valid
      · rename_i yes
        cases valid
        exact proofs.down x l y rr yes
      · cases valid⟩

structure Plan (p : CheckedProc) extends Region where
  private mk ::
  kind : Kind
  blockSize : Nat
  blockPositive : 0 < blockSize
  legality : ∀ q ∈ toRegion.problems kind, Empty q

/-- The dependence problems describe execution order independently of the
    positive strip size. A target may reuse the certificate for another size. -/
def Plan.withBlock (p : Plan proc) (n : Nat) (positive : 0 < n) : Plan proc :=
  {p with blockSize := n, blockPositive := positive}

def Plan.dimensions (plan : Plan p) := plan.toRegion.dimensions

/-- Bound the number of systems before constructing any. Grouping by the
    checked view counts exactly the read/write pairs considered by `pairs`.
    Small schedules avoid allocating a counting table. -/
private def relationBudget (left right : Array Access) : Except Refusal Unit := do
  let limit := 128
  if left.size * right.size ≤ limit then return ()
  let mut counts : Std.HashMap Nat (Nat × Nat) := {}
  for b in right do
    let (all,writes) := counts[b.view]?.getD (0,0)
    counts := counts.insert b.view (all+1, if b.write then writes+1 else writes)
  let requested := left.foldl (fun n a =>
    let (all,writes) := counts[a.view]?.getD (0,0)
    n + (if a.write then all else writes)) 0
  if requested > limit then throw (.budget "dependence pair" requested limit)

def bodyBudget (sites : Nat) : Except Refusal Unit := do
  if sites > 512 then throw (.budget "source body" sites 512)

def accessBudget (accesses : Nat) : Except Refusal Unit := do
  if accesses > 128 then throw (.budget "projected access" accesses 128)

def Plan.certify (p : CheckedProc) (r : Region) (kind : Kind) (blockSize : Nat) : Except Refusal (Plan p) := do
  bodyBudget r.members.size
  let operands := r.stages.foldl (fun n stage => n + stage.accesses.size) 0
  accessBudget operands
  unless kind == .strip do
    let left := r.stages[0]!.accesses
    relationBudget left (if kind == .fusion then r.stages[1]!.accesses else left)
  if r.rows == .lit 0 || r.columns == .lit 0 then throw .geometry
  for (limit,cap) in [(r.rows,r.caps.rows),(r.columns,r.caps.columns)] do
    if let .lit n := limit then unless cap.all (n.toNat ≤ ·) do throw .geometry
  unless r.stages.all (fun stage => stage.dimensions.all fun d => d.dependent.all fun i =>
    i.offset < UInt64.size && i.terms.all fun t =>
      t.scale < UInt64.size && 0 < t.divisor && t.divisor < UInt64.size) do throw .geometry
  unless r.stages.all (fun stage => stage.accesses.all fun a =>
    0 < a.address.rowDivisor && 0 < a.address.columnDivisor &&
    a.address.rowDivisor < UInt64.size && a.address.columnDivisor < UInt64.size &&
    a.address.row < UInt64.size && a.address.column < UInt64.size &&
    a.address.offset + a.width < UInt64.size) do throw .geometry
  if h : 0 < blockSize then
    let proof ← certifyProblems r kind
    return ⟨r,kind,blockSize,h,proof.down⟩
  throw .geometry

def Plan.kindName (plan : Plan p) := plan.kind.name

/-- Tile loops advance by the actual remaining width. This gives an exact
    final tile and prevents an overflowing increment at the word limit. -/
def tileEnd (start limit width : Nat) := start + min width (limit-start)

theorem tile_progress (active : start < limit) (positive : 0 < width) :
    start < tileEnd start limit width ∧ tileEnd start limit width ≤ limit := by
  unfold tileEnd; omega

/-- Every source index has exactly one tile and offset, including the partial
    final tile. These are the coordinates consumed by both renderers. -/
theorem tile_point (width index limit : Nat) (positive : 0 < width) (active : index < limit) :
    let start := index / width * width
    start ≤ index ∧ index < tileEnd start limit width := by
  have divide := Nat.mod_add_div index width
  have within := Nat.mod_lt index positive
  simp only [tileEnd,Nat.mul_comm (index / width) width]
  omega

private theorem quotient_le (d : Nat) (le : x ≤ y) : x/d ≤ y/d := by
  cases d with
  | zero => simp
  | succ k =>
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2
    exact Nat.le_trans (Nat.div_mul_le_self x (k+1)) le

theorem Address.fitted (a : Address) {rows columns i j width extent origin : Nat}
    (iFits : i < rows) (jFits : j < columns)
    (endFits : a.atPoint (rows-1) (columns-1) origin + width ≤ extent) :
    a.atPoint i j origin + width ≤ extent := by
  have ri := Nat.mul_le_mul_left a.row (quotient_le a.rowDivisor (show i ≤ rows-1 by omega))
  have cj := Nat.mul_le_mul_left a.column (quotient_le a.columnDivisor (show j ≤ columns-1 by omega))
  unfold Address.atPoint at *; omega

end Vive.Core.Loops.Affine
