-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Requests

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

def computed : SSA.Value → Bool
  | .param .. | .result .. => true
  | _ => false

private abbrev tracked (v : SSA.Value) := v.home?.isSome

def enlarged (d : Demand) (v : SSA.Value) (m : Mask) : Demand :=
  ⟨d.masks.insert v (m ||| mask d v), if computed v then v :: d.pending else d.pending⟩

theorem add_eq (d : Demand) (v : SSA.Value) (m : Mask) :
    d.add v m = if tracked v ∧ m ||| mask d v ≠ mask d v then enlarged d v m else d := by
  cases v <;> simp [Demand.add,mask,tracked,SSA.Value.home?,enlarged,computed,Id.run]

@[simp] theorem updated (d : Demand) (v : SSA.Value) (m : Mask) :
    mask (enlarged d v m) v = m ||| mask d v := Std.HashMap.getD_insert_self

private theorem other (same : v ≠ w) : mask (enlarged d v m) w = mask d w := by
  simp [mask,enlarged,Std.HashMap.getD_insert,same]

def Includes (d : Demand) (r : Request) := r.1.home?.isSome → Within r.2 (mask d r.1)

def Serves (d : Demand) (rs : List Request) := ∀ r ∈ rs, Includes d r

def Grows (a b : Demand) := ∀ v, Within (mask a v) (mask b v)

theorem Grows.self : Grows d d := fun _ => .refl
theorem Grows.trans (h : Grows a b) (g : Grows b d) : Grows a d := fun v => (h v).trans (g v)
theorem Includes.more (h : Includes a r) (g : Grows a b) : Includes b r := fun ok => (h ok).trans (g r.1)
theorem Serves.more (h : Serves a rs) (g : Grows a b) : Serves b rs := fun r mem => (h r mem).more g

theorem Grows.enlarge (d : Demand) (v : SSA.Value) (m : Mask) : Grows d (enlarged d v m) := by
  intro w
  by_cases eq : v = w
  · subst w; rw [updated]; exact .right
  · rw [other eq]; exact .refl

/-- A changed computed value needs a visit at its enlarged mask.
Earlier pending visits are preserved. -/
structure Adds (a b : Demand) : Prop where
  more : Grows a b
  keeps : a.pending ⊆ b.pending
  queues : ∀ v, computed v → mask a v ≠ mask b v → v ∈ b.pending

theorem Adds.self : Adds d d := ⟨.self,fun _ m => m,fun _ _ ne => (ne rfl).elim⟩

theorem Adds.trans (h : Adds a b) (g : Adds b d) : Adds a d := by
  refine ⟨h.more.trans g.more,fun _ m => g.keeps (h.keeps m),fun v c ne => ?_⟩
  by_cases eq : mask b v = mask d v
  · exact g.keeps (h.queues v c (fun e => ne (e.trans eq)))
  · exact g.queues v c eq

theorem Adds.add (d : Demand) (v : SSA.Value) (m : Mask) : Adds d (d.add v m) := by
  rw [add_eq]
  split
  · refine ⟨.enlarge d v m,?_,fun w c ne => ?_⟩
    · simp only [enlarged]
      split <;> simp
    · by_cases eq : v = w
      · simp [enlarged,eq,c]
      · exact (ne (other eq).symm).elim
  · exact .self

theorem Includes.add (d : Demand) (v : SSA.Value) (m : Mask) : Includes (d.add v m) (v,m) := by
  intro track
  change Within m (mask (d.add v m) v)
  rw [add_eq]
  split
  · rw [updated]; exact .left
  · rename_i stay
    have eq : m ||| mask d v = mask d v := by
      apply Classical.byContradiction
      intro ne
      exact stay ⟨track,ne⟩
    rw [←eq]; exact .left

theorem Adds.perform (d : Demand) (rs : List Request) : Adds d (Worklist.perform d rs) := by
  induction rs generalizing d with
  | nil => exact .self
  | cons r _ ih => exact (Adds.add d r.1 r.2).trans (ih _)

theorem Serves.perform (d : Demand) (rs : List Request) : Serves (Worklist.perform d rs) rs := by
  induction rs generalizing d with
  | nil => simp [Serves]
  | cons r rs ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih _⟩
    exact (Includes.add d r.1 r.2).more (Adds.perform _ _).more

end ViveProofs.Optimization.BitDemand.Worklist
