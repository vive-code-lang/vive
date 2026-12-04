-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BorrowedCallback.Dialogue
import Vive.Core.Reference.Library.Transfer.Exchange

/-! The selected provider has a borrowed receiver and one fresh word promised on success. Its body runs the bound callback according to the supplied dialogue, records each reply and publishes the final word through the checked commit rule. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

def Route (d : Proc) := d.args.length = 2 ∧ ∀ i : Fin 2, ∀ b : Bool, let arg := d.args[i.val]!
  arg.live = decide (i.val = 0) ∧ d.liveOnExit b arg = (i.val == 0 || b)

instance : Decidable (Route d) := by unfold Route; infer_instance

theorem Route.commit (h : Route d) :
    Provider.commit d (slots self) (slots self val) val.isSome = slots self val := by
  apply Array.ext
  · simpa [Provider.commit,slots] using h.1
  intro i hi hj
  have bound : i < 2 := hj
  have facts := h.2 ⟨i,bound⟩ val.isSome
  have valid : i < d.args.length := by rw [h.1]; exact bound
  simp only [getElem!_pos d.args i valid] at facts
  rw [←getElem!_pos _ i hi,Provider.commit_at (getElem?_pos d.args i valid),facts.1,facts.2]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rfl
  · cases val <;> rfl

structure Binding (k : Kind) (src : Program) (p : Checked) (d : Proc) where
  proc : CheckedProc
  boundary : Provider.Boundary src p d
  called : Provider.Callback p d proc
  role : d.nativeLeaf = some (.external (symbol k))
  route : Route d
  handler : Handler k p proc

def bind? (k : Kind) (src : Program) (p : Checked) (q : CheckedProc) : Option (Binding k src p q.decl) := do
  match leaf : q.decl.nativeLeaf with
  | some (.external name) =>
    if h : name = symbol k ∧ Route q.decl then
      let boundary ← (Provider.certify src p q).toOption
      if let .callback proc called _ := boundary.handler then
        return ⟨proc,boundary,called,by rw [leaf,h.1],h.2,←handler? k p proc⟩
    none
  | _ => none

variable (b : Binding k src p d) (script : Script k) (policy : RunPolicy)

def Binding.driver (fuel : Nat) : Provider.Driver (List (Turn k)) := fun leaf inputs mem log => do
  let some (.external name) := leaf.nativeLeaf | throw "expected external callback provider"
  if name != symbol k then throw ("expected " ++ symbol k)
  let ctx ← liveAt inputs 0
  let (after_,next,j) ← script.run p policy b.proc fuel ctx mem
  let out := Provider.commit d (slots after_) (slots after_ j.result) j.result.isSome
  return (⟨j.result.isSome,out,next⟩,log ++ j.turns)

theorem Binding.coherent : (b.driver script policy fuel).coherent := by
  intro l r tag hl hr
  funext v m trace
  unfold driver
  dsimp only
  rw [hl,hr]

theorem Binding.replies (enough : b.handler.bound ≤ fuel) :
    let out := script.journal bias
    Transfer.Replied (b.driver script policy fuel).oracle (symbol k) (slots (receiver bias)) mem log
      ⟨out.result.isSome,slots (receiver bias) out.result,mem⟩ (log ++ out.turns) := by
  let j := script.journal bias
  have read : liveAt (slots (receiver bias)) 0 = .ok (receiver bias) := rfl
  have ans (leaf : Proc) (set_ : leaf.nativeLeaf = some (.external (symbol k))) :
      b.driver script policy fuel leaf (slots (receiver bias)) mem log =
        .ok (⟨j.result.isSome,slots (receiver bias) j.result,mem⟩,log ++ j.turns) := by
    simp [driver,set_,read,b.handler.journal enough,b.route.commit,bind,Except.bind,pure,Except.pure,j]
  dsimp only
  intro out after_
  constructor
  · rintro ⟨leaf,h,ran⟩
    cases (ans leaf h).symm.trans ran
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨d,b.role,ans d b.role⟩

end Vive.Core.Reference.Library.BorrowedCallback
