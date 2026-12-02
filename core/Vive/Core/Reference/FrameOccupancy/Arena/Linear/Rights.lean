-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Parallel
import Vive.Core.Destination.Worker

/-! Whole-program reservation accounting for a scoped arena. Calls can
    move tickets between slots. Threads may share the arena view. -/
namespace Vive.Core.Reference.Ownership.Arena.Linear

inductive Role where
  | pool | view | ticket
  deriving DecidableEq, Repr

def role (d : Proc) (i : Nat) : Option Role :=
  match (Check.slotAt d i).ty with
  | .destinations _ => some .pool
  | .ref (.destinations _) => some .view
  | .destination _ => some .ticket
  | _ => none

def registers (d : Proc) := (List.range d.slots.length).filter fun i => (role d i).isSome
def arguments (d : Proc) := (registers d).filter fun i => i < d.args.length

inductive Key where
  | invalid | owner | ticket (index : Nat)
  deriving DecidableEq

abbrev Counts := Option Nat → Key → Nat

def unit (word key : Key) : Nat := if word = key then 1 else 0

/-- Unoccupied positions contribute nothing. The only owner and all
    views name the current arena, and each ticket contributes one index. -/
def charge (arena : Option Nat) (kind : Option Role) (value : Option Value) (key : Key) : Nat :=
  match kind,value with
  | none,_ | _,none => 0
  | some .pool,some (.opaque name i) =>
    if name = "destinations" ∧ arena = some i then unit .owner key else unit .invalid key
  | some .view,some (.reference (.opaque name i)) =>
    if name = "destinations" ∧ arena = some i then 0 else unit .invalid key
  | some .ticket,some (.word n) =>
    if arena.isSome then unit (.ticket n.toNat) key else unit .invalid key
  | _,_ => unit .invalid key

@[simp] theorem empty (a r k) : charge a r none k = 0 := by
  cases r with
  | none => rfl
  | some kind => cases kind <;> rfl

def localCount (d : Proc) (s : Slots) (a : Option Nat) (k : Key) (i : Nat) :=
  charge a (role d i) s[i]! k

def count (d : Proc) (s : Slots) : Counts :=
  fun a k => weight (localCount d s a k) (registers d)

theorem vacant (h : ∀ i ∈ registers d, s[i]! = none) (a k) : count d s a k = 0 :=
  weight.zero _ (by intro i member; simp [localCount,h i member])

theorem noSlots (h : registers d = []) (s a k) : count d s a k = 0 := by simp [count,h]

theorem unchanged (h : ∀ i ∈ registers d, s[i]! = t[i]!) : count d s = count d t := by
  funext a k
  unfold count weight
  rw [List.map_congr_left (f := localCount d s a k) (g := localCount d t a k) (by
    intro i member; simp [localCount,h i member])]

theorem atMost (hit : i ∈ registers d) (s a k) : localCount d s a k i ≤ count d s a k := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hit
  rw [count,eq,weight.append,weight.cons]
  omega

private theorem change {xs : List Nat} (nodup : xs.Nodup) (member : i ∈ xs)
    (same : ∀ j ∈ xs, i ≠ j → f j = g j) :
    weight f xs + g i = weight g xs + f i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp nodup
    simp only [weight.cons]
    rcases List.mem_cons.mp member with rfl|inside
    · have eq : weight f xs = weight g xs := congrArg List.sum (List.map_congr_left
        (fun j h => same j (.tail _ h) (by intro eq; subst j; contradiction)))
      omega
    · have next := ih rest inside (fun j h => same j (.tail _ h))
      rw [same x (.head _) (by intro eq; subst i; contradiction)]
      omega

theorem update {s : Slots} (hit : i ∈ registers d) (inRange : i < s.size) (v a k) :
    count d (s.set! i v) a k + localCount d s a k i = count d s a k + charge a (role d i) v k := by
  have delta := change (f := localCount d (s.set! i v) a k) (g := localCount d s a k)
    (List.Pairwise.filter _ List.nodup_range) hit (fun j _ away => by simp only [localCount,set_other _ _ away])
  simpa [count,registers,localCount,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inRange] using delta

theorem skip {s : Slots} (out : i ∉ registers d) (v) : count d (s.set! i v) = count d s :=
  unchanged fun _ h => set_other _ _ (fun eq => out (eq.symm ▸ h))

abbrev Stage := Option (Nat × Cells)
def current (stage : Stage) := stage.map Prod.fst

def reserved (xs : Cells) (i : Nat) := xs[i]? matches some .reserved

def expected : Stage → Key → Nat
  | some _,.owner => 1
  | some (_,xs),.ticket i => if reserved xs i then 1 else 0
  | _,_ => 0

def known (stage : Stage) (i : Nat) : Option Cells :=
  stage.bind fun (j,xs) => if i = j then some xs else none

structure Ledger (stage : Stage) (m : Memory) (inventory : Counts) : Prop where
  stores : ∀ i, m.arenas[i]? = known stage i
  exact_ : ∀ k, inventory (current stage) k = expected stage k

def plus (a b : Counts) : Counts := fun id k => a id k + b id k
def nothing : Counts := fun _ _ => 0

theorem Ledger.keep (h : Ledger stage m s) (mem : Unchanged m n)
    (same : ∀ k, t (current stage) k = s (current stage) k) : Ledger stage n t :=
  ⟨by rw [mem.1]; exact h.stores, fun k => (same k).trans (h.exact_ k)⟩

end Vive.Core.Reference.Ownership.Arena.Linear
