-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Member

/-! The purely local interpreter drops the inert host state. The two
    channels produce identical transitions after that projection. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Core Reference

def Maps (a : Dispatch ι ω) (b : Dispatch ι τ) (f : ω → τ) :=
  ∀ i {n args s code z}, a i n args s code z → b i n args (f s) code (f z)

theorem Tick.map (h : Maps a b f) (t : Tick a c s d z) : Tick b c (f s) d (f z) := by
  induction t with
  | enter _ rec => exact .enter rec
  | resume => exact .resume
  | loop => exact .loop
  | request open_ => exact .request (h _ open_)

theorem Path.map (h : Maps a b f) (t : Path a c s d z) : Path b c (f s) d (f z) := by
  induction t with
  | refl => exact .refl
  | cons head _ rec => exact .cons (head.map h) rec

theorem Progress.reflect {a : Dispatch ι ω} {b : Dispatch ι τ} {f : ω → τ} {g : τ → ω} (up : Maps a b f) (down : Maps b a g) (id_ : ∀ x, g (f x) = x)
    (full : Progress b c (f w)) : Progress a c w := by
  intro _ _ t
  rcases full (t.map up) with done | ⟨c,s,step⟩
  · exact .inl done
  · have out := step.map down
    rw [id_] at out
    exact .inr ⟨c,g s,out⟩

private abbrev plain (p : Borrowed.Program) := p.on (.host false (Provider.closed (σ := Unit)))

private theorem project (p : Borrowed.Program) :
    dispatch (plain p) i r args (x,()) c (y,()) ↔ dispatch p i r args x c y := by
  cases r <;> simp [dispatch,replies,Borrowed.Program.reply,Borrowed.Program.on,plain,start,Borrowed.Channel.perform,Launch.provider,Launch.direct,Prod.ext_iff]

private theorem lift (p : Borrowed.Program) : Maps (dispatch p) (dispatch (plain p)) (fun x => (x,())) :=
  fun _ {_ _ _ _ _} ok => (project p).mpr ok

private theorem drop (p : Borrowed.Program) : Maps (dispatch (plain p)) (dispatch p) Prod.fst := by
  rintro i n args ⟨x,⟨⟩⟩ c ⟨y,⟨⟩⟩ ok
  exact (project p).mp ok

theorem Ready.local_ {p : Borrowed.Program} (r : Ready (p.on (.host false Provider.closed)) name args (mem,())) :
    Ready p name args mem := by
  apply Progress.reflect (lift p) (drop p) (fun _ => rfl)
  exact r

end SmallStep

end Vive.Compiler.Correspondence.Lexical
