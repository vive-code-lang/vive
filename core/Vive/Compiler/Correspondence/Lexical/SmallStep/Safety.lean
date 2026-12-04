-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Infinite

/-! An activation can dispatch its next request and remains safe after
    every complete response. At a loop, an inductive invariant
    describes the reachable iteration states. A family closes the
    obligation at internal calls by establishing the callee's entry. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
abbrev Offers (ι : Type) := ι → Request → Packet → Prop

inductive Safe (offers : Offers ι) (reply : Responses ι ω) : {α : Type} → Code ι α → ω → Prop where
  | done : Safe offers reply (.done x) s
  | request (open_ : offers env name args)
      (rest : ∀ {v z}, reply env ⟨name,args,v⟩ s z → Safe offers reply (next v) z) :
      Safe offers reply (.request env name args next) s
  | seq (first : Safe offers reply c s) (rest : ∀ {v z}, Run reply c s v z → Safe offers reply (next v) z) :
      Safe offers reply (.seq c next) s
  | loop {body : β → Code ι (β ⊕ α)} (inv : β → ω → Prop) (initial : inv x s)
      (step : ∀ {a m}, inv a m → Safe offers reply (body a) m)
      (next : ∀ {a m b z}, inv a m → Run reply (body a) m (.inl b) z → inv b z) :
      Safe offers reply (.loop body x) s

def Children (send : Dispatch ι ω) (offers : Offers ι) (reply : Responses ι ω) :=
  ∀ {env name args m body z}, offers env name args → send env name args m body z → Safe offers reply body z

structure Handles (send : Dispatch ι ω) (offers : Offers ι) (reply : Responses ι ω) : Prop where
  ready : ∀ {env name args m}, offers env name args → ∃ body z, send env name args m body z
  child : Children send offers reply
  answers : Answers send reply

namespace Safe
variable {ι ω : Type} {send : Dispatch ι ω} {offers : Offers ι} {reply : Responses ι ω}
variable (service : Handles send offers reply)
include service

theorem live (safe : Safe offers reply x m) : Live send x m := by
  induction safe with
  | done => exact .inl ⟨_,rfl⟩
  | request open_ _ _ =>
    obtain ⟨_,_,start⟩ := service.ready open_
    exact .inr ⟨_,_,.request start⟩
  | seq _ _ ih _ =>
    rcases ih with ⟨v,rfl⟩|⟨x,s,ok⟩
    · exact .inr ⟨_,_,.resume⟩
    · exact .inr ⟨_,_,.enter ok⟩
  | loop => exact .inr ⟨_,_,.loop⟩

omit service in
theorem preserve (child : Children send offers reply) (answers : Answers send reply)
    (tick : Tick send x m y z) (safe : Safe offers reply x m) : Safe offers reply y z := by
  induction tick with
  | request run =>
    cases safe with
    | request available k => exact .seq (child available run) (fun q => k (answers run q))
  | enter move ih =>
    cases safe with
    | seq head rest => exact .seq (ih head) (fun run => rest (move.back (send := send) (reply := reply) answers run))
  | resume =>
    cases safe with
    | seq _ k => exact k .done
  | loop =>
    cases safe with
    | loop inv init ready next =>
      apply Safe.seq (ready init)
      intro v _ run
      cases v
      · exact .loop inv (next init run) ready next
      · exact .done

omit service in
theorem reaches (child : Children send offers reply) (answers : Answers send reply)
    (start : Safe offers reply x m) (run : Path send x m y z) : Safe offers reply y z := by
  induction run with
  | refl => exact start
  | cons t _ ih => exact ih (preserve (send := send) child answers t start)

theorem step (tick : Tick send x m y z) (safe : Safe offers reply x m) : Safe offers reply y z :=
  preserve (send := send) service.child service.answers tick safe

theorem progress (safe : Safe offers reply x m) : Progress send x m := by
  intro _ _ w
  exact (reaches (send := send) service.child service.answers safe w).live service

end Safe

end SmallStep

end Vive.Compiler.Correspondence.Lexical
