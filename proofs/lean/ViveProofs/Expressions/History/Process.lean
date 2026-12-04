-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Streams
import ViveProofs.Expressions.History.Receipt

/-! A transition depends on one optional native effect. The writer
    observes its exact call. Supplying that same effect from a
    different host reproduces the transition. This factorization
    relates a labelled execution to the original transition rule. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

abbrev Rule (α : Type u) := (σ : Type) → Provider.Oracle σ → α → σ → α → σ → Prop

def Under (r : Rule α) (x : α) (e : Option Call) (y : α) :=
  ∀ {σ} (o : Provider.Oracle σ) (a b : σ), provided o a e b → r σ o x a y b

def Factors (r : Rule α) := ∀ {σ} (o : Provider.Oracle σ) {x a y b},
  r σ o x a y b → ∃ e, provided o a e b ∧ Under r x e y

def next (r : Rule α) (o : Provider.Oracle σ) (x y : α × σ) := r σ o x.1 x.2 y.1 y.2

structure Process (α : Type u) where
  rule : Rule α
  factors : Factors rule
  unique : ∀ {σ} (o : Provider.Oracle σ), Provider.Functional o → Unique (next rule o)

namespace Process
variable (m : Process α) {o : Provider.Oracle σ}

def recorded (x : α) (mark : Option Call) (y : α) := m.rule _ writer x none y mark

private theorem independent : m.recorded x e y ↔ Under m.rule x e y := by
  constructor
  · intro h
    obtain ⟨tag,written_,universal⟩ := m.factors writer h
    cases written.mp written_
    exact universal
  · intro h
    exact h writer none e (written.mpr rfl)

theorem decompose : m.rule σ o x a y b ↔ ∃ e, m.recorded x e y ∧ provided o a e b := by
  constructor
  · intro h
    obtain ⟨e,req,move⟩ := m.factors o h
    exact ⟨e,m.independent.mpr move,req⟩
  · rintro ⟨e,move,req⟩
    exact (m.independent.mp move) o _ _ req

def labelled (oracle : Provider.Oracle σ) (x : α × σ) (ticket : Option (Receipt σ)) (y : α × σ) :=
  ∃ mark, m.recorded x.1 mark y.1 ∧ provided oracle x.2 mark y.2 ∧ ticket = stamp mark x.2 y.2

theorem labelled_iff : raw (m.labelled o) x y ↔ next m.rule o x y := by
  constructor
  · rintro ⟨_,e,move,valid,_⟩
    exact m.decompose.mpr ⟨e,move,valid⟩
  · intro h
    obtain ⟨e,move,ok⟩ := m.decompose.mp h
    exact ⟨_,e,move,ok,rfl⟩

def diverges (o : Provider.Oracle σ) (x : α) (a : σ) := Infinite (next m.rule o) (x,a)

def history (o : Provider.Oracle σ) (x : α) (a : σ) (t : Journal σ) := Uses (m.labelled o) (x,a) t

theorem observed : m.diverges o x a ↔ ∃ t, m.history o x a t := by
  change Infinite _ _ ↔ ∃ t, Uses _ _ t
  rw [←emitted]
  have equal := funext fun x => funext fun y => propext (m.labelled_iff (o := o) (x := x) (y := y))
  rw [equal]

private def join (a : (α × σ) × Nat) := (a.1.1,a.1.2,a.2)
private def split (a : α × σ × Nat) := ((a.1,a.2.1),a.2.2)

theorem playback : plays (m.labelled o) t a b ↔ next m.rule (replay o t) (join a) (join b) := by
  constructor
  · rintro ⟨_,⟨e,go,ok,rfl⟩,reads,idx⟩
    exact m.decompose.mpr ⟨e,go,provided_replay.mpr ⟨ok,reads,idx⟩⟩
  · intro h
    obtain ⟨e,go,provided_⟩ := m.decompose.mp h
    obtain ⟨valid,reads,idx⟩ := provided_replay.mp provided_
    exact ⟨_,⟨e,go,valid,rfl⟩,reads,idx⟩

private theorem fixed : Unique (plays (m.labelled o) t) := by
  intro a b c x y
  exact congrArg split (m.unique (replay o t) functional (m.playback.mp x) (m.playback.mp y))

theorem permits : Can (m.labelled o) (x,a) t ↔ m.diverges (replay o t) x (a,0) := by
  rw [can_iff]
  constructor
  · rintro ⟨v,h,steps⟩
    exact ⟨join ∘ v,congrArg join h,fun i => m.playback.mp (steps i)⟩
  · rintro ⟨v,h,steps⟩
    exact ⟨split ∘ v,congrArg split h,fun i => m.playback.mpr (steps i)⟩

theorem precise : m.history o x a t ↔ Minimal (fun k => m.diverges (replay o k) x (a,0)) t :=
  (consumed m.fixed).trans (Minimal.transfer fun _ => m.permits)

end Process

end ViveProofs.Expressions.History
