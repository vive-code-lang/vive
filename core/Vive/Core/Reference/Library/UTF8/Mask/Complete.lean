-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Exceptional

/-! Every fast acceptance identifies a complete eight-octet
    concatenation of Unicode scalar encodings. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Bytes.Lanes (flag)
private theorem seven (h : highs w=0) (i) : val w i<128 := by
  have e := congrArg (fun x => flag x i) h
  dsimp only at e
  rw [top,Bytes.Lanes.unset] at e
  exact Nat.lt_of_not_ge (of_decide_eq_false e)

private theorem plain (h : highs w = 0) : Shape w := by
  have le := seven h
  constructor
  · intro i _
    have a := le i
    have b := le (i+1)
    have c := le (i+2)
    have d := le (i+3)
    unfold continuation demand; omega
  all_goals intro i _ a; have := le i; unfold starts at a; omega

theorem shape (h : accepts w) : Shape w := by
  rcases h with simple | ⟨agree,tail,lo,hi⟩
  · exact plain simple
  constructor
  · intro i _
    rw [←continuation_,←agree,required]
  · intro i lt active
    exact .inr ⟨lower lo lt active,upper hi lt⟩
  · intro i lt active
    exact room tail lt active
  · intro i lt active cont
    have pos := room tail lt active
    have nz : 0<i := by
      have s : 192 ≤ val w i := active
      unfold span width at pos
      split at pos <;> first | omega | split at pos <;> first | omega | split at pos <;> omega
    simpa [show i-1+1=i by omega] using second hi (i := i-1) (by omega) cont

theorem correct (h : accepts w) : scan (Bytes.Lanes.bytes w) 8 = valid 8 := (shape h).complete.valid

end Vive.Core.Reference.Library.UTF8.Mask
