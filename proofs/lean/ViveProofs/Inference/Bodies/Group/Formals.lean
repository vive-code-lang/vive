-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Scope

/-! Formal parameter names enter an empty procedure scope in
    declaration order. Each reads the corresponding shared
    input type from the ground procedure table. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Tracks install)

inductive Parameters : World → List String → List Ty → World → Prop
  | nil : Parameters w [] [] w
  | cons (fresh : w.introduced name = false) (more : Parameters (install w name t) ns ts out) :
      Parameters w (name::ns) (t::ts) out

theorem nil : Parameters w [] [] out ↔ w = out := by
  constructor <;> intro h <;> cases h <;> constructor

theorem cons : Parameters w (n::ns) (t::ts) out ↔
    w.introduced n = false ∧ Parameters (install w n t) ns ts out := by
  constructor
  · intro h; cases h; exact ⟨by assumption,by assumption⟩
  · exact fun h => .cons h.1 h.2

def labels (fs : List Formal) := fs.map (fun p => p.1.text)

def placed (fs : List Formal) : Rule (World × List Ty) (Unit × World) :=
  fun g out ds => Parameters g.1 (labels fs) g.2 out.2 ∧ ds = []

def put (f : Formal) := Elaboration.bind f.1 f.2.1 false true
def bindAll (fs : List Formal) := Traversal.sequence put fs

def Bounded (q : Problem) (fs : List Formal) := ∀ p ∈ fs, p.2.1 < q.store.size

theorem Bounded.captures (slots_ : Bounded q fs) (ctx : Context allowed q) : Captures q.store.size (slots q fs) :=
  fun σ τ eq => Prod.ext (ctx.captures σ τ eq) (List.map_congr_left fun p h => eq _ (slots_ p h))

private def first (name : String) : Rule (World × List Ty) (Unit × World) :=
  fun g => Blocks.introduces name false (g.1,g.2.headD boolTy)

private def tail (fs : List Formal) : Rule ((World × List Ty) × (Unit × World)) (Unit × World) :=
  fun g => placed fs (g.2.2,g.1.2.tail)

theorem formals (fs : List Formal) (ctx : Context allowed q) (bound : Bounded q fs) :
    Tracks q (slots q fs) (placed fs) (bindAll fs) := by
  induction fs generalizing q with
  | nil =>
    exact (Tracks.pure ctx ()).congr (by
      intro σ out ds
      obtain ⟨⟨⟩,dst⟩ := out
      simp [Rule.value,placed,slots,labels,nil,eq_comm])
  | cons f fs ih =>
    have one : Tracks q (slots q (f::fs)) (first f.1.text) (put f) :=
      (Blocks.introduce f.1 false true ctx (bound f (.head _))).congr fun _ _ _ => Iff.rfl
    have all := Tracks.bind (next := fun _ => bindAll fs) (after := tail fs) (bound.captures ctx) one (by
      intro _ z cs step
      have done := ih (ctx.after step) (fun x mem => Nat.lt_of_lt_of_le (bound _ (.tail _ mem)) step.size)
      exact done.congr fun _ _ _ => Iff.rfl)
    exact all.congr (by simp [Rule.then,slots,first,Blocks.introduces,tail,placed,labels,cons,and_assoc])

end ViveProofs.Inference.Bodies.Group
