-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Labels

/-! Compose internal passages through the straight path of a
    counted scalar loop, including an undefined assignment. -/
namespace ViveProofs.Renderer.Views.Mapping.Counter
open Vive C.Views C.Views.Mapping C.Views.Program
open C.Views.Mapping.Fixed (Rows section_ Script)
variable {find : Resolver} {w : Worker} {s : Slots} {m : Heap} {ks : List Saved} {r : Slots → Timed Slots}

def atLabel (w : Worker) (l : String) (m : Heap) (ks : List Saved) (result : Option Slots) :=
  result.elim Next.undefined fun s => Next.go w ⟨l,s,m⟩ ks

abbrev March (find : Resolver) (w : Worker) (l exit : String) (s : Slots) (m : Heap) (ks : List Saved)
    (d : Timed Slots) := Passage find Packed.portable d.steps (.go w ⟨l,s,m⟩ ks) (atLabel w exit m ks d.result)

def after (effect : Option Slots) (r : Slots → Timed Slots) :=
  match effect with | none => Timed.invalid | some next => (r next).next

theorem writeStep (row : w.fetch l = some (.assign p e next))
    (more : ∀ u, compute w.vars s p e = some u → March find w next exit u m ks (r u)) :
    March find w l exit s m ks (after (compute w.vars s p e) r) := by
  have local_ : ClosedAt find w l := localRow row (by simp)
  cases h : compute w.vars s p e <;> unfold March after
  · refine .step local_ ?_
    rw [assignment row,h]
    exact .done
  · refine .step local_ ?_
    rw [assignment row,h]
    exact more _ h

theorem extend_ (first : March find w l next s m ks b)
    (more : ∀ u, b.result = some u → March find w next exit u m ks (r u)) :
    March find w l exit s m ks (b.bind r) := by
  unfold March at *
  cases h : b.result
  · simpa [Timed.bind,atLabel,h] using first
  · rw [h] at first
    simp only [Timed.bind,h,Timed.charge]
    exact first.then_ (more _ h)

theorem portion (rows : Rows w counter pos exit l ops) (s : Slots) :
    March find w l exit s m ks (section_ ops w.vars counter s) := by
  induction rows generalizing s with
  | done => exact .done
  | jump row _ ih =>
    refine .step (localRow row (by simp)) ?_
    simp only [advance,ordinary,row,C.Views.step,Block.eval]
    exact ih s
  | set row _ _ ih => exact writeStep row (fun u _ => ih u)
  | increment row _ ih => exact writeStep row (fun u _ => ih u)

end ViveProofs.Renderer.Views.Mapping.Counter
