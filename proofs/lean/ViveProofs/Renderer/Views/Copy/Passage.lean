-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Worker.Passage
import ViveProofs.Renderer.Views.Copy.Initial

/-! Advance through the required residual rows with an arbitrary
    caller stack. The pass-through helper returns immediately and
    has only the sample by value. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy C.Views.Program
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p)

theorem row (k : Nat) (idx : k < 15) : w.fetch (c.route.label k) = some (c.route.row p k) :=
  c.path.2.2 _ (List.mem_range.mpr idx)

def point (c : Check find w p) (s : Slots) (ks : List Saved) (pc : Nat) (t : Locals) (m : Heap) :=
  Next.go w ⟨c.route.label pc,board w s t,m⟩ ks

abbrev Steps (c : Check find w p) (s : Slots) (ks : List Saved) (n i : Nat) (t : Locals) (m : Heap) (o : Nat) (u : Locals) (h : Heap) :=
  Passage find C.Views.Packed.portable n (point c s ks i t m) (point c s ks o u h)

def scalar (b : Block) := b matches .jump .. | .assign .. | .branch .. | .byte .. | .ret ..

private theorem simple (skip : i ≠ 6) : scalar (c.route.row p i) := by
  unfold Route.row
  split <;> first | rfl | contradiction

private theorem noCall (same : w.fetch l = some b) (ok : scalar b) : ClosedAt find w l := by
  intro site hit
  cases Option.some.inj (same.symm.trans hit)
  contradiction

private theorem first (same : w.fetch l = some b) (ok : scalar b) (post : b.eval w.vars s m = some (.running f)) :
    advance find w ⟨l,s,m⟩ ks = .go w f ks := by
  cases b <;> first | contradiction | simp [advance,ordinary,same,C.Views.step,post]

theorem motion (same : w.fetch l = some b) (ok : scalar b) (post : b.eval w.vars s m = some (.running f)) :
    Passage find C.Views.Packed.portable 1 (.go w ⟨l,s,m⟩ ks) (.go w f ks) := by
  refine .step (noCall same ok) ?_
  rw [first same ok post]
  exact .done

theorem movement (idx : i < 15) (skip : i ≠ 6)
    (eval : (c.route.row p i).eval w.vars (board w s t) m = some (.running ⟨c.route.label k,board w s v,h⟩)) :
    Steps c s ks 1 i t m k v h := by
  exact motion (row c i idx) (simple c skip) eval

theorem assign (idx : i < 15) (skip : i ≠ 6)
    (form : c.route.row p i = .assign dst e (c.route.label k))
    (val : C.Views.value (access w s t) e = some x)
    (put : putWord w.vars (board w s t) dst x = some (board w s v)) :
    Steps c s ks 1 i t m k v m := by
  apply movement c idx skip
  unfold access at val
  simp [form,Block.eval,val,put]

private theorem passes (seen : readWord slots (n+5) = some b) :
    Call.gather vars slots m [sampleArg n] = some #[some (.word b)] := by
  have same : slots[n+5]? = some (some (.word b)) := by unfold readWord at seen; split at seen <;> cases seen; assumption
  simp [Call.gather,Call.Route.pass,Call.actual,sampleArg,same]

private theorem restored : Call.restore slots child [sampleArg n] = slots := by
  simp [Call.restore,sampleArg]
  apply Array.ext (by simp)
  intro i h₁ h₂
  simp

theorem identity (a : Inputs w s j) (seen : t.sample = atom b) : Steps c s ks 2 6 t m 7 t m := by
  obtain ⟨ready,dest,bind_,direct,ret⟩ := c.identity
  have chosen : c.helper.forward = none := Option.isNone_iff_eq_none.mp direct
  let args : Slots := #[some (.word b)]
  let saved : Saved := ⟨w,board w s t,[sampleArg w.params.length],c.route.site⟩
  let frame := C.Views.initial c.helper.worker args m
  have gathered : Call.gather w.vars (board w s t) m [sampleArg w.params.length] = some args := passes (sample a.room t seen)
  have call : w.fetch (c.route.label 6) = some (.call c.route.site) := row c 6 (by decide)
  have internal : ClosedAt find w (c.route.label 6) := by
    intro site hit
    cases Block.call.inj (Option.some.inj (call.symm.trans hit))
    simp [c.found]
  have entering : advance find w ⟨c.route.label 6,board w s t,m⟩ ks = .go c.helper.worker frame (saved::ks) := by
    simp [advance,ordinary,call,enter,Call.Site.rejected,ready,c.found,bind_,gathered,select,chosen,frame,saved]
  have done : c.helper.worker.fetch frame.label = some (.ret true) := ret
  have leaving : advance find c.helper.worker frame (saved::ks) = point c s ks 7 t m := by
    simp [advance,ordinary,done,C.Views.step,Block.eval,leave,saved,restored,C.Scalar.Invocation.exit,dest,point]
    rfl
  refine .step internal ?_
  rw [entering]
  refine .step (noCall done rfl) ?_
  rw [leaving]
  exact .done

end ViveProofs.Renderer.Views.ByteCopy
