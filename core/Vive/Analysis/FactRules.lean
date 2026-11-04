import Std

/-! Finite fact transfer with proved preservation and implication rules. -/
namespace Vive.Analysis.FactRules

variable {Fact State : Type} [BEq Fact] [LawfulBEq Fact]

def Valid (holds : State → Fact → Prop) (facts : List Fact) (state : State) :=
  ∀ fact ∈ facts, holds state fact

structure Rule (holds : State → Fact → Prop) (step : State → State → Prop) where
  premises : List Fact
  conclude : Fact
  sound : ∀ {s t}, step s t → Valid holds premises s → holds t conclude

variable {holds : State → Fact → Prop} {step : State → State → Prop}
variable {rules : List (Rule holds step)}
variable {keep : Fact → Bool} {facts domain left right : List Fact} {s t : State}

@[inline] def transfer (domain : List Fact) (keep : Fact → Bool)
    (rules : List (Rule holds step)) (facts : List Fact) : List Fact :=
  domain.filter fun fact => (facts.contains fact && keep fact) ||
    rules.any fun rule => rule.conclude == fact && rule.premises.all facts.contains

theorem transfer_sound
    (preserve : ∀ {fact s t}, keep fact = true → step s t → holds s fact → holds t fact)
    (good : Valid holds facts s) (transition : step s t) :
    Valid holds (transfer domain keep rules facts) t := by
  intro fact member
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp member).2 with kept | added
  · obtain ⟨old, stays⟩ := Bool.and_eq_true_iff.mp kept
    exact preserve stays transition (good fact (List.contains_iff_mem.mp old))
  · obtain ⟨rule, _, derives⟩ := List.any_eq_true.mp added
    obtain ⟨eq, checked⟩ := Bool.and_eq_true_iff.mp derives
    rw [← beq_iff_eq.mp eq]
    exact rule.sound transition
      (fun premise h => good premise (List.contains_iff_mem.mp ((List.all_eq_true.mp checked) premise h)))

def join (left right : List Fact) := left.filter right.contains

theorem join_right (good : Valid holds right s) : Valid holds (join left right) s :=
  fun fact member => good fact (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

end Vive.Analysis.FactRules
