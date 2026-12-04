-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Infer
import ViveProofs.Inference.Bodies.Declarations.Claims

/-! A possible report chooses one joint ground typing
    of the written declarations and reads the lexical
    occurrences of a selected source body. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Declarations (Typing Admissible)

def Possible (s : Schema) (ws : Array Work) (w : Work) (r : Report) :=
  ∃ v, Typing s ws v ∧ At s.env none v w r

theorem possible {s : Schema} (h : Typing s ws v) (mem : w ∈ ws) : ∃ r, At s.env none v w r := by
  obtain ⟨ds,g⟩ := h.2 w (Array.mem_toList.mpr mem)
  obtain ⟨r,p⟩ := describes g
  exact ⟨r,ds,g,p⟩

private theorem extract (built : Group.Joint env binder v ws all)
    (same_ : ∀ ds, Group.Joint env binder v ws ds → ds = all)
    (mem : w ∈ ws) (a : Group.Procedure env binder w v xs) (b : Group.Procedure env binder w v ys) : xs = ys := by
  induction built with
  | nil => simp at mem
  | next head tail ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact List.append_cancel_right ((same_ _ (.next a tail)).trans (same_ _ (.next b tail)).symm)
    · exact ih (fun ds h => List.append_cancel_left (same_ _ (.next head h))) mem

theorem single {s : Schema} (admit : Admissible s ws) (typed : Typing s ws v) (member : w ∈ ws)
    (left : At s.env none v w x) (right : At s.env none v w y) : x = y := by
  obtain ⟨uses,principal,_⟩ := admit
  obtain ⟨g,ds,b⟩ := Group.whole_iff.mp typed
  obtain ⟨us,a,ca⟩ := left
  obtain ⟨vs,b',cb⟩ := right
  have fixed : ∀ ds_, Group.Joint s.env none v ws.toList ds_ → ds_ = ds := by
    intro ds_ p
    exact (principal.2 v () ds_ g p).2.trans (principal.2 v () ds g b).2.symm
  rw [extract b fixed (Array.mem_toList.mpr member) a b'] at ca
  exact ca.unique cb

end ViveProofs.Inference.Bodies.Occurrences.Rows
