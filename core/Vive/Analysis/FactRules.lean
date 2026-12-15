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
variable {keep : Fact → Bool} {facts left right : List Fact} {s t : State}

/-- Test every rule against the input. A consequence established on
    this edge cannot serve as a premise for another rule on the same edge. -/
@[inline] def transfer (keep : Fact → Bool) (rules : List (Rule holds step)) (facts : List Fact) : List Fact :=
  rules.foldr (fun rule out =>
    if rule.premises.all facts.contains then out.insert rule.conclude else out) (facts.filter keep)

theorem mem_transfer {f : Fact} :
    f ∈ transfer keep rules facts ↔ (f ∈ facts ∧ keep f = true) ∨
      ∃ r ∈ rules, f = r.conclude ∧ r.premises.all facts.contains = true := by
  induction rules with
  | nil => simp [transfer]
  | cons r rs ih =>
    change f ∈ (if r.premises.all facts.contains then
      (transfer keep rs facts).insert r.conclude else transfer keep rs facts) ↔ _
    by_cases enabled : r.premises.all facts.contains <;> simp [enabled, ih, -List.all_eq_true, or_left_comm]

theorem select (good : Valid holds facts s) (hit : left.all facts.contains) : Valid holds left s :=
  fun f h => good f (List.contains_iff_mem.mp ((List.all_eq_true.mp hit) f h))

theorem transfer_sound
    (preserve : ∀ {fact s t}, keep fact = true → step s t → holds s fact → holds t fact)
    (good : Valid holds facts s) (transition : step s t) :
    Valid holds (transfer keep rules facts) t := by
  intro fact member
  rcases mem_transfer.mp member with ⟨old, stays⟩ | ⟨rule, _, rfl, checked⟩
  · exact preserve stays transition (good fact old)
  · exact rule.sound transition (select good checked)

/-- Preserve the left order. An incoming edge that forgets all facts
    clears the row without walking the old facts. -/
@[inline] def join (left right : List Fact) :=
  if right.isEmpty then [] else left.filter right.contains

theorem join_eq (left right : List Fact) : join left right = left.filter right.contains := by
  cases right <;> simp [join]

theorem mem_right (member : x ∈ join left right) : x ∈ right := by
  rw [join_eq] at member
  exact List.contains_iff_mem.mp (List.mem_filter.mp member).2

theorem join_right (good : Valid holds right s) : Valid holds (join left right) s :=
  fun fact member => good fact (mem_right member)

theorem joined {p : Fact → Prop} (agreed : join left right == left)
    (known : ∀ x ∈ right, p x) : ∀ x ∈ left, p x := by
  rw [←beq_iff_eq.mp agreed]
  exact fun x member => known x (mem_right member)

end Vive.Analysis.FactRules
