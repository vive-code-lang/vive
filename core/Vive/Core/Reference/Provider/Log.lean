-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Invocation
import Vive.Core.Reference.Provider.Replay

/-! Observe a provider call at the boundary where it receives the
    prepared arguments and reports its answer. Carrying this history
    in the host state preserves the interpreter's possible outcomes. -/
namespace Vive.Core.Reference.Provider

abbrev Observer (σ α : Type) := NativeLeaf → Slots → Memory → σ → Effect → σ → List α

def recording (oracle : Oracle σ) (events : Observer σ α) : Oracle (σ × List α) :=
  fun leaf args m before out after =>
    oracle leaf args m before.1 out after.1 ∧ after.2 = before.2 ++ events leaf args m before.1 out after.1

theorem Step.forgetLog (s : Step p policy (recording oracle events) f stack m before n after) :
    Step p policy oracle f stack m before.1 n after.1 := by
  cases s with
  | ordinary ran => exact .ordinary ran
  | foreign call =>
    cases call with
    | dispatch site prep found native reply => exact .foreign (.dispatch site prep found native reply.1)

theorem Step.withLog (s : Step p policy oracle f stack m host n next) (events : Observer _ α) (xs : List α) :
    ∃ ys, Step p policy (recording oracle events) f stack m (host,xs) n (next,ys) := by
  cases s with
  | ordinary ran => exact ⟨_,.ordinary ran⟩
  | foreign call =>
    cases call with
    | dispatch site prep found native reply =>
      have emit {leaf args out} (answer : oracle leaf args m host out next) :
          ∃ ys, recording oracle events leaf args m (host,xs) out (next,ys) :=
        ⟨xs ++ events leaf args m host out next,answer,rfl⟩
      obtain ⟨ys,here⟩ := emit reply
      exact ⟨ys,.foreign (.dispatch site prep found native here)⟩

theorem Execution.forgetLog (h : Execution p policy (recording oracle events) f stack m before result mem last) :
    Execution p policy oracle f stack m before.1 result mem last.1 := by
  induction h with
  | stop edge => exact .stop edge.forgetLog
  | next edge _ ih => exact .next edge.forgetLog ih

theorem Execution.withLog (h : Execution p policy oracle f stack m host result mem final)
    (events : Observer _ α) (xs : List α) :
    ∃ ys, Execution p policy (recording oracle events) f stack m (host,xs) result mem (final,ys) := by
  induction h generalizing xs with
  | stop edge =>
    obtain ⟨_,step⟩ := edge.withLog events xs
    exact ⟨_,.stop step⟩
  | next edge _ ih =>
    obtain ⟨ys,step⟩ := edge.withLog events xs
    obtain ⟨_,rest⟩ := ih ys
    exact ⟨_,.next step rest⟩

theorem Execution.log_iff (events : Observer _ α) (xs : List α) :
    Execution p policy oracle f stack m host result mem final ↔
      ∃ ys, Execution p policy (recording oracle events) f stack m (host,xs) result mem (final,ys) :=
  ⟨fun h => h.withLog events xs,fun ⟨_,h⟩ => h.forgetLog⟩

theorem Invocation.forgetLog (h : Invocation p policy (recording oracle events) q args m before result mem last) :
    Invocation p policy oracle q args m before.1 result mem last.1 := by
  cases native : q.decl.nativeLeaf <;> simp only [Invocation,native] at h ⊢
  · exact h.forgetLog
  · obtain ⟨_,reply,tag,last⟩ := h
    exact ⟨_,reply.1,tag,last⟩

def Driver.recording (driver : Driver σ) (events : Observer σ α) : Driver (σ × List α) :=
  fun proc args m state => do
    let (out,next) ← driver proc args m state.1
    let items := proc.nativeLeaf.elim [] (fun leaf => events leaf args m state.1 out next)
    return (out,next,state.2 ++ items)

theorem Driver.recording_oracle (driver : Driver σ) (events : Observer σ α) :
    (driver.recording events).oracle = Provider.recording driver.oracle events := by
  funext leaf args m before out after
  apply propext
  constructor
  · rintro ⟨d,native,run⟩
    obtain ⟨⟨eff,k⟩,edge,done_⟩ := Result.bind_ok run
    cases done_
    exact ⟨⟨d,native,edge⟩,by simp [native]⟩
  · rintro ⟨⟨d,native,run⟩,seen⟩
    refine ⟨d,native,?_⟩
    simp [Driver.recording,run,native,← seen,pure,Except.pure,bind,Except.bind]

end Vive.Core.Reference.Provider
