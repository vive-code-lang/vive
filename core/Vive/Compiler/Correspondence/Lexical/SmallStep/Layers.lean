-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Observe

/-! A local activation can reach a pending request directly or by
    entering a child that can reach it. The number of unfinished
    calls in any finite prefix gives a sufficient descent budget. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
def layer (send : Dispatch ι ω) (supply : Responses ι ω) (watch : Watch ι ω) : Nat → Watch ι ω
  | 0 => watch
  | n+1 => fun i req args m => watch i req args m ∨ Notices.Child send supply (layer send supply watch n) i req args m

abbrev Within (send : Dispatch ι ω) (supply : Responses ι ω) (watch : Watch ι ω) (n : Nat) (c : Code ι α) (m : ω) :=
  Notices supply (layer send supply watch n) c m

namespace Within
variable {send : Dispatch ι ω} {supply : Responses ι ω} {watch : Watch ι ω}

theorem deeper (n : Nat) : ∀ i r args m, layer send supply watch n i r args m → layer send supply watch (n+1) i r args m := by
  induction n with
  | zero => exact fun _ _ _ _ h => .inl h
  | succ n ih =>
    rintro _ _ _ _ (direct|⟨c,z,child,hit⟩)
    · exact .inl direct
    · exact .inr ⟨c,z,child,Notices.mono ih hit⟩

theorem back (h : Answers send supply) (move : Tick send a x b y) (end_ : Within send supply watch n b y) :
    Within send supply watch (n+1) a x :=
  Notices.back (send := send) (supply := supply) h (deeper n) (fun _ _ _ _ => Or.inr) move end_

theorem reached (h : Answers send supply) (seen : Visible send watch c m) : ∃ n, Within send supply watch n c m := by
  obtain ⟨_,_,path,hit⟩ := seen
  induction path with
  | refl => exact ⟨0,Notices.current hit⟩
  | cons t _ ih =>
    obtain ⟨n,v⟩ := ih hit
    exact ⟨n+1,back (supply := supply) h t v⟩

theorem visible {c : Code ι α} (h : Satisfies send supply) (v : Within send supply watch n c m) : Visible send watch c m := by
  induction n generalizing α c m with
  | zero => exact Notices.visible h (fun ok => .here (.request ok)) v
  | succ n ih =>
    apply Notices.visible (send := send) (supply := supply) h _ v
    intro _ _ _ _ _ _ hit
    rcases hit with direct|⟨_,_,prepare,seen⟩
    · exact .here (.request direct)
    · exact Visible.before (.request prepare) (ih seen).nest

theorem exact (h : Satisfies send supply) (a : Answers send supply) :
    Visible send watch c m ↔ ∃ n, Within send supply watch n c m :=
  ⟨reached (send := send) (supply := supply) a,fun ⟨_,v⟩ => visible (send := send) (supply := supply) h v⟩

end Within

end SmallStep

end Vive.Compiler.Correspondence.Lexical
