-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Control
import Vive.Compiler.Correspondence.Lexical.SmallStep.Plan

/-! Decompose the source procedure's structured operations into
    resumable control. Completing the outer scope publishes its answer. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
def Plan.indexed {σ α β : Type} {r : σ → Region Event α β} (part : ∀ i, Plan ι (r i)) :
    Plan ι (fun (x : σ × α) => r x.1 x.2) :=
  ⟨fun env x => (part x.1).code env x.2,fun i j x => (part x.1).sites i j x.2,fun {_ _ _ x _ _ _} => (part x.1).exact⟩

def control (ι : Type) : Control (fun r => Plan ι r) where
  pure := Plan.pure
  compute := Plan.compute
  seq := Plan.seq
  cases := Plan.cases
  loop := Plan.loop
  indexed := Plan.indexed
  blocked := Plan.blocked

def publish : Flow → Code ι (Option Packet)
  | .inr (.answer value) => .done value
  | _ => .blocked

def invoke (env : ι) (p : Procedure) (args : Packet) :=
  ((control ι).procedure p |>.code env args).seq publish

theorem Shadows.invoke : Shadows i j (invoke i p args) (invoke j p args) := by
  refine .seq (((control _).procedure p).sites i j args) ?_
  rintro (_|(_|_|_)) <;> first | exact .blocked | exact .done

private theorem Run.published {value : Option Packet} : Run supply (publish a) s value z ↔ a = .inr (.answer value) ∧ s = z := by
  constructor
  · intro h
    rcases a with _|(_|_|_) <;> cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem Run.invoke {env : ι} : Run supply (SmallStep.invoke env p args) s out z ↔
    ∃ log, p.yields args log out ∧ Region.Trace (supply env) s log z := by
  rw [SmallStep.invoke,seq_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨rfl,rfl⟩ := published.mp last
    exact ((control ι).procedure p).exact.mp first
  · intro body
    exact ⟨_,_,((control ι).procedure p).exact.mpr body,.done⟩

end SmallStep

end Vive.Compiler.Correspondence.Lexical
