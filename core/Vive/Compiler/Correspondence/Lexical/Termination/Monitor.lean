-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Movement

/-! Follow a selected lexical word through declarations and pattern
    bindings. The restored binding order identifies the same watched
    position after the temporary names leave scope. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
structure Gauge where
  key : Binding
  cost : UInt64 → Nat

def Gauge.rank (g : Gauge) (s : Scope) := g.cost ((getWord s g.key).getD 0)

private theorem skip {extra start out : Scope} {key : Binding} (fresh : key ∉ extra.map Prod.fst)
    (shape : frame out = frame (extra ++ start)) : out.lookup key = (out.drop extra.length).lookup key := by
  induction extra generalizing out with
  | nil => simp
  | cons a extra ih =>
    obtain ⟨n,v⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    cases out with
    | nil => simp [frame] at shape
    | cons p xs =>
      obtain ⟨k,w⟩ := p
      simp only [List.cons_append,frame_add,List.cons.injEq,Prod.mk.injEq] at shape
      obtain ⟨⟨rfl,_⟩,more⟩ := shape
      simpa only [List.lookup,beq_eq_false_iff_ne.mpr fresh.1,List.length_cons,List.drop_succ_cons] using ih fresh.2 more

private theorem Gauge.close {g : Gauge} {extra start out : Scope} (fresh : g.key ∉ extra.map Prod.fst)
    (shape : frame out = frame (extra ++ start)) : g.rank out = g.rank (out.drop extra.length) := by
  simp only [Gauge.rank,getWord,skip fresh shape]

private theorem Gauge.enter {g : Gauge} {extra start : Scope} (fresh : g.key ∉ extra.map Prod.fst) :
    g.rank (extra ++ start) = g.rank start := by simpa using Gauge.close (start := start) fresh rfl

private theorem Stride.scoped {g : Gauge} (step : Stride g.rank body) (same : Stable body) {extra start : Scope}
    (fresh : g.key ∉ extra.map Prod.fst) (run : body (extra ++ start) log out) :
    Travel g.rank step.pace start (Flow.remove extra.length out) := by
  have moved := step.moves run
  have shape := same (fun y => y = frame (extra ++ start)) rfl run
  have prev := Gauge.enter (start := start) fresh
  rcases out with _|(_|_|_) <;> first
    | exact True.intro
    | have next_ := Gauge.close fresh shape; simpa only [Travel,Flow.remove,prev,next_] using moved

private theorem pop (s : Flow) : Flow.remove 1 s = s.pop := by
  rcases s with _|(_|_|_) <;> simp [Flow.remove,Flow.pop]

namespace Stride
variable {g : Gauge}

def declare {a : Action} (h : g.key ≠ .named n) (step : Stride g.rank a) (same : Stable a) :
    Stride g.rank (Lexical.after (Computation.action (enter true n d e)) (a.seq (.pure Flow.pop))) where
  pace := step.pace
  moves := by
    rintro x tr y ⟨v,_,_,begin_,rest,_⟩
    rcases (Computation.run_handle ..).mp begin_ with ⟨_|ws,_,rfl⟩ | ⟨_,_,rfl⟩
    · obtain ⟨_,rfl⟩ := rest; exact True.intro
    · obtain ⟨z,_,_,ran,⟨_,rfl⟩,_⟩ := rest
      have ran_ : a ([(.named n,ws)] ++ x) _ z := ran
      have mv := step.scoped same (extra := [(.named n,ws)]) (by simpa) ran_
      simpa only [List.length_singleton,pop] using mv
    · obtain ⟨_,rfl⟩ := rest; exact True.intro

def Excludes (key : Binding) (arms : Arms) := ∀ i : Fin arms.size, key ∉ arms[i].names.map (fun n => Binding.named n.1.text)
instance : Decidable (Excludes key arms) := by unfold Excludes; infer_instance

private def common (pace : Fin n → Pace) : Pace :=
  ⟨decide (∀ i, (pace i).normal = true),decide (∀ i, (pace i).again = true)⟩

private theorem shares (pace : Fin n → Pace) (i : Fin n) : (pace i).implies (common pace) :=
  ⟨fun h => (of_decide_eq_true h) i,fun h => (of_decide_eq_true h) i⟩

def inspect {arms : Arms} {a : Fin arms.size → Action} (fresh : Excludes g.key arms)
    (step : ∀ i, Stride g.rank (a i)) (same : ∀ i, Stable (a i)) : Stride g.rank (arms.run e a) where
  pace := common (fun i => (step i).pace)
  moves := by
    rintro x tr y ⟨z,_,_,before,after_,_⟩
    rcases (Computation.run_handle ..).mp before with ⟨_|ws,_,rfl⟩|⟨_,_,rfl⟩
    · obtain ⟨_,rfl⟩ := after_; exact True.intro
    · simp only [Arms.route] at after_
      split at after_
      · obtain ⟨_,rfl⟩ := after_; exact True.intro
      · rename_i i hit
        obtain ⟨v,_,_,part,⟨_,rfl⟩,_⟩ := after_
        let extra := arms[i].names.capture ws
        have avoid : g.key ∉ extra.map Prod.fst := by simpa [extra,Bindings.capture,Function.comp_def] using fresh i
        have mv := (step i).scoped (same i) (start := x) avoid part
        have run := mv.implies (shares (fun j => (step j).pace) i)
        simpa [extra,Bindings.capture] using run
    · obtain ⟨_,rfl⟩ := after_; exact True.intro

end Stride

end Termination

end Vive.Compiler.Correspondence.Lexical
