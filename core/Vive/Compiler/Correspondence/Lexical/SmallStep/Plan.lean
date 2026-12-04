-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Sites

/-! Interpret each source region as lexical control. Its executions under
    complete request responses are exactly the finite derivations of
    the original region relation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
def Evaluates (body : Region Event α β) (respond : Region.Meaning Event ω) (v : α) (s : ω) (a : β) (z : ω) :=
  ∃ log, body v log a ∧ Region.Trace respond s log z

structure Plan (ι : Type) (body : Region Event α β) where
  code : ι → α → Code ι β
  sites : ∀ i j x, Shadows i j (code i x) (code j x)
  exact : ∀ {ω} {supply : Responses ι ω} {env x s v z},
    Run supply (code env x) s v z ↔ Evaluates body (supply env) x s v z

namespace Plan

def pure (f : α → β) : Plan ι (.pure f) :=
  ⟨fun _ v => .done (f v),fun _ _ _ => .done,by intro _ _ _ _ _ _ _; simp [Evaluates,Region.pure,and_assoc,eq_comm]⟩

def blocked : Plan ι (fun (_ : α) _ (_ : β) => False) where
  code := fun _ _ => .blocked
  sites := fun _ _ _ => .blocked
  exact := by
    intro _ _ _ _ _ _ _
    constructor
    · intro p; cases p
    · rintro ⟨_,h,_⟩; cases h

def compute (f : α → Computation β) : Plan ι (Computation.action f) :=
  ⟨fun i a => Code.compute i (f a),fun _ _ _ => Shadows.compute _,Run.compute⟩

def cases (a : Plan ι r) (b : Plan ι s) : Plan ι (.cases r s) where
  code := fun env => Sum.elim (a.code env) (b.code env)
  sites := by
    rintro i j (x|y)
    · exact a.sites i j x
    · exact b.sites i j y
  exact := by
    rintro _ _ _ (x|y) _ _ _
    · exact a.exact
    · exact b.exact

def seq (a : Plan ι r) (b : Plan ι s) : Plan ι (.seq r s) where
  code := fun env x => .seq (a.code env x) (b.code env)
  sites := fun i j x => .seq (a.sites i j x) (b.sites i j)
  exact := by
    intro _ _ _ _ _ _ _
    constructor
    · intro h
      obtain ⟨_,_,first,last⟩ := Run.seq_iff.mp h
      obtain ⟨_,r_,l⟩ := a.exact.mp first
      obtain ⟨_,s_,k⟩ := b.exact.mp last
      exact ⟨_,⟨_,_,_,r_,s_,rfl⟩,l.append k⟩
    · rintro ⟨_,⟨_,_,_,first,last,rfl⟩,tr⟩
      obtain ⟨_,l,k⟩ := tr.split
      exact .seq (a.exact.mpr ⟨_,first,l⟩) (b.exact.mpr ⟨_,last,k⟩)

private theorem repeats {c : Code ι β} (h : Run supply c s v z) :
    ∀ {α} {f : Region Event α (α ⊕ β)} (step : Plan ι f) (x : α), c = .loop (step.code env) x →
      Evaluates (.Repeat f) (supply env) x s v z := by
  induction h <;> intro α f step x eq <;> cases eq
  case stop h _ =>
    obtain ⟨_,last,trace⟩ := step.exact.mp h
    exact ⟨_,.stop last,trace⟩
  case more first _ _ ih =>
    obtain ⟨_,body,head⟩ := step.exact.mp first
    obtain ⟨_,next,tail⟩ := ih step _ rfl
    exact ⟨_,.more body next,head.append tail⟩

def loop {f : Region Event α (α ⊕ β)} (step : Plan ι f) : Plan ι (.Repeat f) where
  code := fun env => .loop (step.code env)
  sites := fun i j _ => .loop (step.sites i j)
  exact := by
    intro _ _ _ _ a _ _
    refine ⟨fun h => repeats h step _ rfl,?_⟩
    rintro ⟨_,run,log⟩
    induction run generalizing a with
    | stop h => exact .stop (step.exact.mpr ⟨_,h,log⟩)
    | more h _ ih =>
      obtain ⟨_,l,k⟩ := log.split
      exact .more (step.exact.mpr ⟨_,h,l⟩) (ih k)

end Plan

end SmallStep

end Vive.Compiler.Correspondence.Lexical
