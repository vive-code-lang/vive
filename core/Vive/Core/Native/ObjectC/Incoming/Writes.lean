-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.State
import Vive.Core.Reference.Typing.Active

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.Interleaving
open Machine (Scope Kind Cells)
open Reference.FrameOccupancy.Composition (layout)
variable {ctx : Scope} {f : Addresses} {m : Memory} {s : Slots} {c : Cells}

abbrev WriteShape (ctx : Scope) (p : Checked) (q : CheckedProc) (dst src : Nat) (shape : ObjectShape) :=
  ctx.kind dst = .view shape.layout.size ∧
    Interleaving.Objects.fits p.records shape (layout p.records ((Core.Typing.env p q.decl default).ty src))

theorem Ready.written (st : Ready ctx f base m s c) (valid : WriteShape ctx p q dst src t)
    (physical : Typed.Active p root notes policy q start pc s) (ran : runOp policy s m (.object (.write dst i src t)) = .ok out) :
    Confined (other f) m out.mem := by
  obtain ⟨v,desc,frame⟩ := Interleaving.Objects.written ran valid.2 (physical.physical.slot src).typed
  exact frame.weaken (st.writer valid.1 desc)

private theorem same (ran : runOp policy s m (.object (.write dst i src t)) = .ok out) : out.slots = s := by
  obtain ⟨_,_,more⟩ := Result.bind_ok ran
  obtain ⟨_,_,more⟩ := Result.bind_ok more
  dsimp only at more
  split at more
  · cases more; rfl
  simp only [pure_bind] at more
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done; rfl

private theorem Ready.redirect (st : Ready ctx f base m s c) (kind_ : ctx.kind i = .view stride)
    (kept : Carries i c vals) : Ready ctx f base m s vals := by
  intro j v hit
  by_cases eq : i = j
  · subst j
    have h := st hit
    rw [kind_] at h ⊢
    exact h
  · rw [kept j eq]
    exact st hit

theorem Ready.store (st : Ready ctx f base m s c) (valid : WriteShape ctx p q dst src t)
    (physical : Typed.Active p root notes policy q start pc s) (ran : runOp policy s m (.object (.write dst i src t)) = .ok out)
    (kept : Carries dst c vals) : Ready ctx f base out.mem out.slots vals ∧ Confined (other f) m out.mem := by
  have edit := st.written valid physical ran
  rw [same ran]
  exact ⟨Ready.after (st.redirect valid.1 kept) edit,edit⟩

abbrev WindowShape (ctx : Scope) (dst src : Nat) (l : ObjectShape.Opening) :=
  ctx.kind dst = .view l.layout.size ∧ ctx.kind src = .view l.parentStride

theorem Ready.window (st : Ready ctx f base m s c) (shape : WindowShape ctx dst src l)
    (ran : runOp policy s m (.object (.view dst src i n l)) = .ok out)
    (kept : Carries dst c vals) : Ready ctx f base out.mem out.slots vals ∧ Confined (other f) m out.mem := by
  have mem : out.mem = m := Interleaving.Objects.observed ran rfl rfl (by simp)
  rw [mem]
  refine ⟨?_,.refl⟩
  rcases Interleaving.Objects.openedRange ran with nop | ⟨v,next,read,e,reg,lo,hi⟩
  · rw [nop]; exact st.redirect shape.1 kept
  rw [e]
  apply st.put kept
  rw [shape.1]
  intro _ eq
  cases eq
  exact (st.writer shape.2 read).inside reg lo hi

end Vive.Core.Native.ObjectC.Incoming
