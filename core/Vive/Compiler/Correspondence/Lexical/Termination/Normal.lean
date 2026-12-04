-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Infinite

/-! Strong normalization of lexical continuations. Every possible next
    command must itself settle, allowing independent choices of the world
    at each transition. A postcondition records the possible returned
    values, so the rest of a sequence can depend on the result. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
variable {send : Dispatch ι ω}

inductive Ends (send : Dispatch ι ω) (Q : α → Prop) : Code ι α → Prop where
  | mk (done : ∀ {v}, c = .done v → Q v) (step : ∀ {w d z}, Tick send c w d z → Ends send Q d) : Ends send Q c

namespace Ends
variable {Q : α → Prop}

theorem done (out : Q v) : Ends send Q (.done v) :=
  .mk (fun eq => by cases eq; exact out) (fun t => by cases t)

theorem blocked : Ends send Q .blocked := .mk (fun eq => by cases eq) (fun t => by cases t)

theorem weaken (end_ : Ends send Q c) (qual : ∀ v, Q v → R v) : Ends send R c := by
  induction end_ with
  | mk done _ ih => exact .mk (fun eq => qual _ (done eq)) (fun t => ih t)

theorem seq {r : α → Code ι β} (end_ : Ends send Q c) (rest : ∀ v, Q v → Ends send R (r v)) :
    Ends send R (.seq c r) := by
  induction end_ with
  | mk done _ ih =>
    refine .mk (fun eq => by cases eq) ?_
    intro _ _ _ go
    cases go with
    | enter step => exact ih step
    | resume => exact rest _ (done rfl)

theorem request (child : ∀ {c w z}, send i req args w c z → Ends send (fun _ => True) c)
    (rest : ∀ v, Ends send Q (r v)) : Ends send Q (.request i req args r) := by
  refine .mk (fun eq => by cases eq) ?_
  intro _ _ _ go
  cases go with
  | request entered => exact (child entered).seq (fun v _ => rest v)

theorem loop {r : α → Code ι (α ⊕ β)} (body : Ends send Q' (.seq (r x) (Code.resume r))) :
    Ends send Q' (.loop r x) := by
  refine .mk (fun eq => by cases eq) ?_
  intro _ _ _ t
  cases t; exact body

theorem finite (end_ : Ends send Q c) (live : Progress send c w) : ∃ v z, Finite send c w v z ∧ Q v := by
  induction end_ generalizing w with
  | mk done _ ih =>
    rcases live .refl with ⟨v,rfl⟩ | ⟨d,z,t⟩
    · exact ⟨v,w,.refl,done rfl⟩
    · obtain ⟨u,k,run,ok⟩ := ih t (fun p => live (.cons t p))
      exact ⟨u,k,.cons t run,ok⟩

theorem no_infinite (end_ : Ends send Q c) : ¬Endless send c w := by
  intro inf
  induction end_ generalizing w with
  | mk _ _ ih =>
    obtain ⟨⟨d,z⟩,t,tail⟩ := Vive.Analysis.Infinite.tail inf
    exact ih t tail

end Ends

end Termination

end Vive.Compiler.Correspondence.Lexical
