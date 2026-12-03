-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Unit
import Vive.C.Scalar.Motion.Unit
import Vive.C.Scalar.Motion.Intermediate

/-! Split a unit through an intermediate definition list. A function
    can use either transformation, or both if their intermediate
    function validates in both directions. -/
namespace Vive.C.Scalar.Motion
namespace Combined

inductive Choice (h c : Worker) (offer : Providers) where
  | motion (pair : Motion.Pair h c offer)
  | peeled (pair : Peeling.Pair h c)
  | both (text : String) (m : Worker) (picked : Parser.parseWorker text = some m)
      (local_ : Foreign.Parser.read text = none) (fast : Motion.Pair h m offer) (slow : Peeling.Pair m c)

private def bridge (h c : Worker) (offer : Providers) (original : String) : Option (Choice h c offer) := do
  let text ← intermediate? original
  if local_ : (Foreign.Parser.read text).isNone then
    match hit : Parser.parseWorker text with
    | none => none
    | some m => return .both text m hit (Option.isNone_iff_eq_none.mp local_) (← (Motion.validate h m offer).toOption) (← (Peeling.validate m c).toOption)
  else none

def choose (h c : Worker) (originals : List String := []) (offer : Providers := unavailable) : Except String (Choice h c offer) := do
  if let .ok p := Peeling.validate h c then return .peeled p
  match Motion.validate h c offer with
  | .ok m => return .motion m
  | .error why =>
    if let some b := originals.findSome? (bridge h c offer) then return b
    throw why

abbrev strategy (offer : Providers) : Profiles.Strategy where
  Pair := fun h c => Choice h c offer
  plain := fun w => .motion (Motion.plain w offer)
  validate := fun h c xs => choose h c xs offer
  named := fun p => match p with
    | .motion r => r.named
    | .peeled r => r.named
    | .both _ _ _ _ m t => m.named.trans t.named

abbrev family (ds : List String) := strategy (providers ds)
abbrev Units (hs cs : List String) := Profiles.Units (family hs) hs cs

theorem worker (p : Choice h c offer) : ∃ mid, Nonempty (Motion.Pair h mid offer) ∧ Nonempty (Peeling.Pair mid c) := by
  cases p with
  | motion r => exact ⟨_,⟨r⟩,⟨Peeling.plain _⟩⟩
  | peeled r => exact ⟨_,⟨Motion.plain _ _⟩,⟨r⟩⟩
  | both _ _ _ _ a b => exact ⟨_,⟨a⟩,⟨b⟩⟩

private abbrev Matched (s : Profiles.Strategy) (a b : String) :=
  Profiles.Workers s (Parser.parseWorker a) (Parser.parseWorker b) ∧ Profiles.Compatible a b

private theorem same (text : String) (s : Profiles.Strategy) : Matched s text text :=
  ⟨Profiles.identical _ _,.inl rfl⟩

private theorem select (u : Matched (strategy offer) hot cold) :
    ∃ text, Matched (Motion.strategy offer) hot text ∧ Matched Peeling.strategy text cold := by
  obtain ⟨p,ok⟩ := u
  rcases ok with rfl | ⟨a,b⟩
  · exact ⟨_,same _ _,same _ _⟩
  generalize x : Parser.parseWorker hot = h at p
  generalize y : Parser.parseWorker cold = c at p
  cases p with
  | absent =>
    exact ⟨cold,⟨by rw [x,y]; exact .absent,.inr ⟨a,b⟩⟩,same _ _⟩
  | present link =>
    cases link with
    | motion m => exact ⟨cold,⟨by rw [x,y]; exact .present m,.inr ⟨a,b⟩⟩,same _ _⟩
    | peeled p => exact ⟨hot,same _ _,⟨by rw [x,y]; exact .present p,.inr ⟨a,b⟩⟩⟩
    | both text _ picked local_ m p =>
      exact ⟨text,⟨by rw [x,picked]; exact .present m,.inr ⟨a,local_⟩⟩,
        ⟨by rw [picked,y]; exact .present p,.inr ⟨local_,b⟩⟩⟩

private theorem split (u : Profiles.Units (strategy offer) hs cs) :
    ∃ mid, Profiles.Units (Motion.strategy offer) hs mid ∧ Peeling.Units mid cs := by
  induction u with
  | empty => exact ⟨[],.empty,.empty⟩
  | more pair foreign tail ih =>
    obtain ⟨mid,m,p⟩ := ih
    obtain ⟨text,⟨m₁,f₁⟩,⟨m₂,f₂⟩⟩ := select ⟨pair,foreign⟩
    exact ⟨text::mid,.more m₁ f₁ m,.more m₂ f₂ p⟩

theorem unit (u : Units hs cs) : ∃ mid, Motion.Units hs mid ∧ Peeling.Units mid cs := split u

end Combined

end Vive.C.Scalar.Motion
