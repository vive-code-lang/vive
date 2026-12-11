-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WrittenSlots
import Vive.Core.FormalPlan

/-! The descriptor rule follows one input through a checked body. Its
compiled implementation processes all inputs in one scan of the body. -/
namespace Vive.Core.ByteInputs

/-- Private workers may copy a retained byte view or typed slice descriptor.
    Both copies name the original storage. -/
abbrev Plan := FormalPlan.Plan

def contains (plan : Plan) (name : String) (i : Nat) : Bool :=
  (plan.lookup name).any (·.contains i)

/-- The byte store changes the storage region. Byte loads write only their
    scalar destination. A forwarded slot needs the callee's same guarantee at
    every matching position, including repeated shared actuals. -/
def retains (plan : Plan) (i : Nat) : Instr → Bool
  | .step (.call name _ args _) .. =>
    args.zipIdx.all fun (a, j) => a != i || contains plan name j
  | .step op .. => Range.preservesSlot i op
  | _ => true

open FormalPlan (Edge Rules)

/-- A call transfers the decision to its matching formal positions. -/
def localKeeps (i : Nat) : Instr → Bool
  | .step (.call ..) .. => true
  | line => retains [] i line

def edges (i : Nat) : Instr → List Edge
  | .step (.call name _ args _) .. => args.zipIdx.filterMap fun (a,j) =>
      if a == i then some (name,j) else none
  | _ => []

def collect (i : Nat) : List Instr → List Edge → Option (List Edge)
  | [], acc => some acc
  | line :: rest, acc =>
    if localKeeps i line then collect i rest (edges i line ++ acc) else none

/-- Keep the candidates in input order, with all required callee positions. -/
abbrev collectInputs (inputs : List Nat) (code : Array Instr) : Rules :=
  let lines := code.toList
  inputs.filterMap fun i => (collect i lines []).map (i,·)

/-- A live row records the callee positions that must retain this descriptor. -/
private abbrev Rows := Array (Option (List Edge))

@[inline] private def row (rows : Rows) (i : Nat) := rows[i]?.join

/-- Visit actuals backwards so even repeated slots keep the callee's order. -/
@[inline] private def forward (name : String) (slot : Nat) (state : Nat × Rows) :=
  let j := state.1 - 1
  (j,state.2.modify slot (·.map ((name,j) :: ·)))

@[inline] private def fill (value : Option (List Edge)) (rows : Rows) (keys : List Nat) :=
  keys.foldl (fun rows i => rows.setIfInBounds i value) rows

/-- An unknown write invalidates every row. -/
private def update (rows : Rows) : Instr → Option Rows
  | .step (.call name _ args _) .. => some (args.foldr (forward name) (args.length,rows)).2
  | .step op .. => (Range.writtenSlots true op).map (fill none rows)
  | _ => some rows

private def collectBySlot (inputs : List Nat) (code : Array Instr) : Rules :=
  let initial := fill (some []) (Array.replicate (inputs.max?.getD 0 + 1) none) inputs
  let rows := code.foldlM update initial
  rows.elim [] fun rows => inputs.filterMap fun i => (row rows i).map (i,·)

private theorem forwarded (name : String) (args : List Nat) (rows : Rows) (i start : Nat) :
    let result := args.foldr (forward name) (start + args.length,rows)
    result.1 = start ∧ row result.2 i = (row rows i).map (((args.zipIdx start).filterMap
      fun (a,j) => if a == i then some (name,j) else none) ++ ·) := by
  have changeRow (t : Rows) (a j : Nat) :
      row (t.modify a (·.map ((name,j) :: ·))) i =
        if a = i then (row t i).map ((name,j) :: ·) else row t i := by
    unfold row
    rw [Array.getElem?_modify]
    split <;> cases t[i]? <;> rfl
  induction args generalizing start with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨pos,dep⟩ := ih (start+1)
    simp only [List.length_cons,List.foldr_cons,List.zipIdx_cons,forward]
    rw [show start + (rest.length + 1) = start + 1 + rest.length by omega,pos]
    simp only [Nat.add_sub_cancel,changeRow,dep]
    by_cases h : a = i <;> simp [h,Option.map_map,Function.comp_def]

private theorem filled (v : Option (List Edge)) (rows : Rows) (keys : List Nat) (i : Nat) :
    row (fill v rows keys) i = if i ∈ keys then (if i < rows.size then v else none) else row rows i := by
  unfold fill
  induction keys generalizing rows with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons,ih]
    by_cases h : i ∈ rest
    · simp [h]
    by_cases same : a = i
    · subst a; simp [row,h,Array.getElem?_setIfInBounds_self]; split <;> rfl
    · simp [row,h,same,Ne.symm same]

private theorem updated (rows : Rows) (i : Nat) (ins : Instr) :
    (update rows ins).bind (row · i) =
      if localKeeps i ins then (row rows i).map (edges i ins ++ ·) else none := by
  have primitive (op : Op) :
      ((Range.writtenSlots true op).map (fill none rows)).bind (row · i) =
        if Range.preservesSlot i op then (row rows i).map ([] ++ ·) else none := by
    unfold Range.preservesSlot
    cases Range.writtenSlots true op with
    | none => simp [row]
    | some keys => simp [filled]
  unfold update
  split
  · next name _ args _ _ _ =>
      have h := (forwarded name args rows i 0).2
      simp only [Nat.zero_add] at h
      exact h
  · next op yes no ordinary =>
      have noCall : ∀ name types args windows y n, (IR.Instruction.step op yes no : Instr)
          ≠ .step (.call name types args windows) y n := by
        intro name types args windows y n h
        exact ordinary name types args windows (IR.Instruction.step.inj h).1
      rw [localKeeps.eq_2 _ _ noCall,retains.eq_2 _ _ _ _ _ ordinary,edges.eq_2 _ _ noCall]
      exact primitive op
  · split <;> simp_all [localKeeps,retains,edges]

private theorem collected (rows : Rows) (i : Nat) (code : List Instr) :
    (code.foldlM update rows).bind (row · i) = (row rows i).bind (collect i code) := by
  induction code generalizing rows with
  | nil => cases h : row rows i <;> simp [h,collect]
  | cons line rest ih =>
    rw [List.foldlM_cons]
    change ((update rows line).bind (rest.foldlM update)).bind _ = _
    rw [Option.bind_assoc]
    simp only [ih]
    rw [← Option.bind_assoc,updated]
    cases row rows i <;> simp [collect] <;> split <;> rfl

private theorem filterMap_eq {xs : List α} {f g : α → Option β} (h : ∀ i ∈ xs, f i = g i) :
    xs.filterMap f = xs.filterMap g := by
  simpa [List.filterMap_map] using congrArg (List.filterMap id) (List.map_congr_left h)

@[csimp] private theorem collectInputs_eq : collectInputs = collectBySlot := by
  funext inputs code
  unfold collectInputs collectBySlot
  dsimp only
  rw [← Array.foldlM_toList]
  have outputs (result : Option Rows) :
      (result.elim [] fun rows => inputs.filterMap fun i => (row rows i).map (i,·)) =
      inputs.filterMap (fun i => (result.bind (row · i)).map (i,·)) := by
    cases result <;> simp
  rw [outputs]
  apply filterMap_eq
  intro i found
  dsimp only
  have bound : i < inputs.max?.getD 0 + 1 := Nat.lt_succ_of_le (List.le_max?_getD_of_mem found)
  rw [collected,filled,if_pos found,Array.size_replicate,if_pos bound]
  rfl

end Vive.Core.ByteInputs
