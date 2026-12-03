-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Outputs
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Visibility

namespace ViveProofs.Scheduling.Lexical.Host.Owned
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned.Exact (Projection)
open ViveProofs.HostEntry (Status Reported resultValues)

private def published (d : Proc) := (vacantParams d.args.zipIdx).filter (fun (s,_) => d.liveOnExit true s)

/-- Every explicitly returned host field belongs to a visible
    role of the source value protocol. -/
def visible (d : Proc) (fields : Projection) := ∀ pair ∈ published d, fields.contains pair.2 = true
instance : Decidable (visible d fields) := by unfold visible; infer_instance

private theorem integer (p : Projection) (ok : p.contains i) :
    readInteger (p.project xs) (.reg i) = readInteger xs (.reg i) := by
  have cell : (p.project xs)[i]?.join = xs[i]?.join := by
    rw [←CallInventory.value_eq_join,←CallInventory.value_eq_join,p.slot,if_pos ok]
  simp only [readInteger,liveAt,cell]

private theorem traverse {f g : α → Result β} {items : List α} (same : ∀ item ∈ items, f item = g item) :
    items.mapM f = items.mapM g := by
  induction items with
  | nil => rfl
  | cons a xs ih => rw [List.mapM_cons,List.mapM_cons,same a (.head _),ih (fun _ h => same _ (.tail _ h))]

private theorem outputs (ok : visible d p) : resultValues d (p.project xs) = resultValues d xs := by
  unfold resultValues
  have eq (item : Slot × Nat) (hit : item ∈ published d) :
      (do return (item.1.name, ← readInteger (p.project xs) (.reg item.2))) =
        (do return (item.1.name, ← readInteger xs (.reg item.2))) := by rw [integer p (ok item hit)]
  exact traverse eq

private theorem status (ok : visible d p) :
    Status d (.returned flag (p.project xs)) yes words why ↔ Status d (.returned flag xs) yes words why := by
  constructor
  · intro h; cases h with
    | success fields => exact .success ((outputs ok).symm.trans fields)
    | refusal => exact .refusal
  · intro h; cases h with
    | success fields => exact .success ((outputs ok).trans fields)
    | refusal => exact .refusal

theorem report (ok : visible d p) :
    Reported g d (.returned flag (p.project xs)) m r bs ↔ Reported g d (.returned flag xs) m r bs := by
  constructor
  · rintro ⟨st,a,b,c,k,bytes⟩; exact ⟨(status ok).mp st,a,b,c,k,bytes⟩
  · rintro ⟨st,a,b,c,k,bytes⟩; exact ⟨(status ok).mpr st,a,b,c,k,bytes⟩

end ViveProofs.Scheduling.Lexical.Host.Owned
