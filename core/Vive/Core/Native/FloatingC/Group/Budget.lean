-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Group.Image

/-!
# A checked instruction budget across the mixed call graph

Each program counter carries its remaining execution budget.
Its required cost is one for the current step, the largest of
the feasible continuations, and the callee's entry cost at an
ordinary call. A reverse sweep proposes costs, and each round
propagates another level of nested calls. `Forward` checks
all the resulting inequalities. The simulation uses these
checked inequalities to prove termination within the root cost.
-/

namespace Vive.Core.Native.FloatingC.Group

variable {p : Checked} {u : C.TranslationUnit} {i j : Nat}

abbrev Weights := Std.HashMap (Key × Nat) Nat

def cost (weights : Weights) (key : Key) (pc : Nat) := weights.getD (key,pc) 0

abbrev remaining (weights : Weights) (f : Member p u) := cost weights f.key

def future (weights : Weights) (f : Member p u) (pc : Nat) :=
  match f.proc.code[pc]? with
  | some (.jump target) => remaining weights f target
  | some (.step op yes no) =>
    max (remaining weights f yes) (if op.canTakeFailure then remaining weights f no else 0)
  | _ => 0

def child (weights : Weights) (f : Member p u) (pc : Nat) :=
  match f.request pc with
  | some r => cost weights r.key 0
  | none => 0

def charge (weights : Weights) (f : Member p u) (pc : Nat) :=
  1 + child weights f pc + future weights f pc

-- Compare old costs only until the first change. The rest of that
-- sweep can then write the proposed costs without another lookup.
private def update (f : Member p u) (pc : Nat) (state : Weights × Bool) :=
  let (table,changed) := state
  let steps := charge table f pc
  if changed || steps != remaining table f pc then (table.insert (f.key,pc) steps,true) else state

private def sweep (members : List (Member p u)) (weights : Weights) : Weights × Bool :=
  members.foldr (fun f w => (List.range f.proc.code.size).foldr (update f) w) (weights,false)

-- A round that changed no entry has reached the fixed point.
private def propose (members : List (Member p u)) : Nat → Weights → Weights
  | 0, table => table
  | rounds+1, table =>
    let (next,changed) := sweep members table
    if changed then propose members rounds next else next

variable {links : Links p u}

def Image.weights (c : Image p n sym u links) : Weights :=
  propose c.members c.members.length {}

def Image.budget (c : Image p n sym u links) := remaining c.weights c.root 0

abbrev Weights.Covers (table : Weights) (members : List (Member p u)) :=
  ∀ f ∈ members, ∀ pc ∈ f.pcs, charge table f pc ≤ remaining table f pc

-- Take the proposal before traversing the members, so each PC checks
-- the same table instead of repeating the sweeps for the whole group.
instance (table : Weights) (members : List (Member p u)) : Decidable (table.Covers members) := by
  unfold Weights.Covers
  infer_instance

abbrev Image.Forward (c : Image p n sym u links) := c.weights.Covers c.members

/-- Recover the root's bound from the table that passed the check. -/
def Image.budget? (c : Image p n sym u links) : Option {steps : Nat // c.Forward ∧ steps = c.budget} :=
  let table := c.weights
  if checked : table.Covers c.members then some ⟨remaining table c.root 0, checked, rfl⟩ else none

theorem continuation (weights : Weights) {f : Member p u} (fetch : f.proc.code[i]? = some ins) (edge : j ∈ Instr.successors ins) :
    remaining weights f j ≤ future weights f i := by
  rw [future, fetch]
  cases ins with
  | ret | fault => contradiction
  | jump target =>
    simp [Instr.successors, Instr.edges] at edge
    subst j
    exact Nat.le_refl _
  | step op yes no =>
    cases h : op.canTakeFailure <;> simp [Instr.successors, Instr.edges, h] at edge ⊢
    · subst j
      exact Nat.le_refl _
    · rcases edge with rfl|rfl <;> omega

end Vive.Core.Native.FloatingC.Group
