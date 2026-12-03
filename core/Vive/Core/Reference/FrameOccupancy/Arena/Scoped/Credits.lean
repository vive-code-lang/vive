-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Route

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (Role role Kind registers arguments)

/-- An arena's identity carries its element type. Two differently named
    views can point to the same arena. The ticket word alone carries no ID. -/
structure Pool where
  id : Nat
  ty : Ty
  deriving DecidableEq

inductive Credit
  | invalid
  | owner (pool : Pool)
  | view (pool : Pool)
  | ticket (pool : Pool) (index : Nat)
  deriving DecidableEq

abbrev Counts := Credit → Nat

def plus (a b : Counts) : Counts := fun k => a k + b k
def nothing : Counts := fun _ => 0

def itemType (d : Proc) (i : Nat) :=
  match (Check.slotAt d i).ty with
  | .destinations t | .ref (.destinations t) | .destination t => t
  | _ => .word

/-- Look up the exact view named by an authored ticket declaration. -/
def parent (d : Proc) (i : Nat) : Option Nat :=
  let src := (Check.slotAt d i).exactRoot?.bind (fun name => (Check.slotIndex d name).toOption)
  match src with
  | some j => if role d i = some .ticket ∧ Kind d j .view then some j else none
  | none => none

theorem parent_view (hit : parent d i = some j) : Kind d j .view := by
  unfold parent at hit
  dsimp only at hit
  split at hit <;> try contradiction
  split at hit <;> simp_all

def anchor (d : Proc) (s : Slots) (i : Nat) := (parent d i).bind fun j => s[j]!

def classify (kind : Option Role) (t : Ty) (v bound : Option Value) : Option Credit :=
  match kind, v, bound with
  | none, _, _ | _, none, _ => none
  | some .pool, some (.opaque tag id), _ => if tag = "destinations" then some (.owner ⟨id,t⟩) else some .invalid
  | some .view, some (.reference (.opaque tag id)), _ => if tag = "destinations" then some (.view ⟨id,t⟩) else some .invalid
  | some .ticket, some (.word w), some (.reference (.opaque tag id)) =>
    if tag = "destinations" then some (.ticket ⟨id,t⟩ w.toNat) else some .invalid
  | _, _, _ => some .invalid

def credit (d : Proc) (s : Slots) (i : Nat) :=
  classify (role d i) (itemType d i) s[i]! (anchor d s i)

@[simp] theorem vacant (kind t bound) : classify kind t none bound = none := by
  cases kind <;> simp [classify]

def unit (claim : Option Credit) (k : Credit) := if claim = some k then 1 else 0

@[simp] theorem unit_none (k) : unit none k = 0 := rfl

def cost (d : Proc) (s : Slots) (k : Credit) (i : Nat) := unit (credit d s i) k

def count (d : Proc) (s : Slots) : Counts := fun k => weight (cost d s k) (registers d)

theorem atMost (hit : i ∈ registers d) (s k) : cost d s k i ≤ count d s k := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hit
  rw [count,eq,weight.append,weight.cons]
  omega

theorem credit_eq {s t : Slots} (eq : s[i]! = t[i]!)
    (same : s[i]! ≠ none → ∀ j, parent d i = some j → s[j]! = t[j]!) :
    credit d s i = credit d t i := by
  unfold credit
  by_cases empty : s[i]! = none
  · rw [← eq,empty,vacant,vacant]
  rw [eq]
  unfold anchor
  cases h : parent d i
  · rfl
  · rename_i j
    simp [same empty j h]

theorem unchanged {s t : Slots} (same : ∀ i ∈ registers d, s[i]! = t[i]!) : count d s = count d t := by
  funext k
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hit
  rw [cost,cost,credit_eq (same i hit) (fun _ _ par => same _ (parent_view par).1)]

theorem skip {s : Slots} (out : i ∉ registers d) (v) : count d (s.set! i v) = count d s :=
  unchanged fun _ h => set_other _ _ (fun eq => out (eq.symm ▸ h))

def Detached (d : Proc) (s : Slots) (i : Nat) :=
  ∀ j ∈ registers d, parent d j = some i → s[j]! = none

theorem Detached.ofRole {s : Slots} (h : role d i ≠ some .view) : Detached d s i :=
  fun _ _ par => (h (parent_view par).2).elim

theorem set {s : Slots} (hit : i ∈ registers d) (free : Detached d s i) (v k) :
    count d (s.set! i v) k + cost d s k i = count d s k + cost d (s.set! i v) k i := by
  apply Linear.change (List.Pairwise.filter _ List.nodup_range) hit
  intro j member ne
  rw [cost,cost,credit_eq (set_other _ _ ne)]
  intro live z par
  by_cases same : i = z
  · subst z
    exact (live ((set_other _ _ ne).trans (free j member par))).elim
  exact set_other _ _ same

theorem noLocals (ready : Linear.NoLocals d s) (k) : count d s k = weight (cost d s k) (arguments d) := by
  apply Linear.omitZero
  intro i hit past
  simp [cost,credit,ready _ hit (by simpa using past)]

theorem noArgs (ready : Linear.NoLocals d s) (empty : arguments d = []) : count d s = nothing := by
  funext k
  simp [noLocals ready, empty, nothing]

/-- If work retains a live ticket, its anchor is retained as well. -/
def ClosedOver (d : Proc) (s : Slots) (xs : List Nat) :=
  ∀ i ∈ Linear.outside d xs, s[i]! ≠ none → ∀ j, parent d i = some j → j ∉ xs

def Adds (before after : Counts) (r : Credit) :=
  ∀ k, after k = before k + unit (some r) k

theorem Adds.more (change_ : Adds f g r) : g r = f r + 1 := by simp [change_ r,unit]

theorem Adds.other (change_ : Adds f g r) (h : k ≠ r) : g k = f k := by simp [change_ k,unit,Ne.symm h]

theorem Adds.with (h : Adds f g r) (outside : Counts) : Adds (plus f outside) (plus g outside) r := by
  intro k
  rw [plus,plus,h k]
  omega

theorem set_here {s : Slots} (room : i < s.size) (v) : (s.set! i v)[i]! = v := by
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,room]

theorem issueCredit {s : Slots} (slot : i ∈ registers d) (free : Detached d s i) (empty : s[i]! = none)
    (issued : credit d (s.set! i v) i = some r) : Adds (count d s) (count d (s.set! i v)) r := by
  intro k
  have update := set slot free v k
  rw [cost,cost,issued] at update
  simpa only [credit,empty,vacant,unit_none,Nat.add_zero] using update

theorem clearCredit {s : Slots} (slot : i ∈ registers d) (free : Detached d s i)
    (used : credit d s i = some r) : Adds (count d (s.set! i none)) (count d s) r := by
  have gone : (s.set! i none)[i]! = none := by change (moveArgs s [i])[i]! = none; simp [move_at]
  intro k
  have update := set slot free none k
  rw [cost,cost,used] at update
  simpa only [credit,gone,vacant,unit_none,Nat.add_zero] using update.symm

end Vive.Core.Reference.Ownership.Arena.Scoped
