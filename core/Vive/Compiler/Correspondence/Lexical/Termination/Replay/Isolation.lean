-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Programs

/-! A pure reduction fixes the next lexical continuation in every
    world and leaves the world intact. A path of such reductions
    yields one exact answer. An infinite path excludes every
    finite answer, even with nondeterministic external services. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
variable {local_ : Dispatch ι Unit} {send : Dispatch ι ω}

def Isolates (local_ : Dispatch ι Unit) (send : Dispatch ι ω) :=
  ∀ {i req args next}, local_ i req args () next () → ∀ w c z, send i req args w c z ↔ c = next ∧ z = w

theorem forced (h : Isolates local_ send) (go : Tick local_ a u b w) :
    ∀ m c z, Tick send a m c z ↔ c = b ∧ z = m := by
  induction go with
  | request child =>
    intro m c z
    constructor
    · intro step
      cases step with
      | request g =>
        obtain ⟨rfl,rfl⟩ := (h child _ _ _).mp g
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .request ((h child _ _ _).mpr ⟨rfl,rfl⟩)
  | enter go ih =>
    intro m c z
    constructor
    · intro step
      cases step with
      | enter step =>
        obtain ⟨rfl,rfl⟩ := (ih _ _ _).mp step
        exact ⟨rfl,rfl⟩
      | resume => cases go
    · rintro ⟨rfl,rfl⟩
      exact .enter ((ih _ _ _).mpr ⟨rfl,rfl⟩)
  | resume =>
    intro m c z
    constructor
    · intro step
      cases step with
      | enter g => cases g
      | resume => exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .resume
  | loop =>
    intro m c z
    constructor
    · intro step; cases step; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .loop

private theorem lands (h : Isolates local_ send) (go : Path local_ c s final t)
    (stop : final = .done v) : Ends send (· = v) c := by
  induction go with
  | refl => cases stop; exact .done rfl
  | cons head tail ih =>
    refine .mk (fun r => by cases r; cases head) (fun step => ?_)
    obtain ⟨rfl,_⟩ := (forced h head _ _ _).mp step
    exact ih stop

theorem normal (h : Isolates local_ send) (go : Finite local_ c () v ()) : Ends send (· = v) c :=
  lands h go rfl

private theorem quotes (h : Isolates local_ send) (go : Path local_ c s final t) (stop : final = .done v) :
    Finite send c m x z ↔ x = v ∧ z = m := by
  induction go with
  | refl =>
    cases stop
    constructor
    · intro fin
      cases fin with
      | refl => exact ⟨rfl,rfl⟩
      | cons bad _ => cases bad
    · rintro ⟨rfl,rfl⟩
      exact .refl
  | cons head tail ih =>
    constructor
    · intro fin
      cases fin with
      | refl => cases head
      | cons step rest =>
        obtain ⟨rfl,rfl⟩ := (forced h head _ _ _).mp step
        exact (ih stop).mp rest
    · intro eq
      exact .cons ((forced h head _ _ _).mpr ⟨rfl,rfl⟩) ((ih stop).mpr eq)

theorem answer (h : Isolates local_ send) (go : Finite local_ c () v ()) :
    Finite send c m x z ↔ x = v ∧ z = m := quotes h go rfl

theorem endless (h : Isolates local_ send) (go : Endless local_ c ()) : Endless send c m := by
  obtain ⟨r,start,next⟩ := go
  exact ⟨fun n => ((r n).1,m),by simp [start],fun i => (forced h (next i) _ _ _).mpr ⟨rfl,rfl⟩⟩

private theorem follows (h : Isolates local_ send) (path : Path send c m d z)
    (go : Endless local_ c ()) : Endless local_ d () := by
  induction path with
  | refl => exact go
  | cons head _ ih =>
    obtain ⟨⟨d,_⟩,step,tail⟩ := Analysis.Infinite.tail go
    obtain ⟨rfl,_⟩ := (forced h step _ _ _).mp head
    exact ih tail

theorem unfinished (h : Isolates local_ send) (go : Endless local_ c ()) (run : Finite send c m v z) : False := by
  obtain ⟨_,bad,_⟩ := Analysis.Infinite.tail (follows h run go)
  cases bad

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
