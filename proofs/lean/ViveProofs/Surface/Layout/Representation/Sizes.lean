-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Declarations

/-! Filling the declared types installs nonempty collections of
    fields and variants over the temporary name reservations. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

open Effects
open Environment.Declarations (Value Group value group groups install fill populate)

def Present (kind : Kind) (e : TypeEnv) (n : String) :=
  match kind with
  | .product => ∃ fs, e.records[n]? = some fs ∧ 0 < fs.size
  | .variant => ∃ vs, e.sums[n]? = some vs ∧ 0 < vs.size
  | .resource => True

def Sized (e : TypeEnv) := ∀ mode n, stored mode e n → Present mode e n

private theorem placed (v : Value) (ok : NonemptyValue v) :
    Present kind e n ∨ key kind v = some n → Present kind (Environment.Declarations.install e v) n := by
  cases kind <;> cases v <;>
    simp [Present,Environment.Declarations.install,key,Std.HashMap.getElem?_insert]
  all_goals split <;> simp_all [NonemptyValue]

private theorem words (xs : List String) (start : TypeEnv) (has : Present kind start n) :
    Present kind (xs.foldl Environment.Declarations.word start) n := by
  induction xs generalizing start with
  | nil => exact has
  | cons x xs ih =>
    apply ih
    unfold Environment.Declarations.word
    split <;> cases kind <;> exact has

private theorem accumulate {step : TypeEnv → α → TypeEnv} {ok add : α → Prop}
    (consume : ∀ v e, ok v → Present kind e n ∨ add v → Present kind (step e v) n)
    (xs : List α) (e) (valid : ∀ v ∈ xs, ok v) (seed : Present kind e n ∨ ∃ v ∈ xs, add v) :
    Present kind (xs.foldl step e) n := by
  induction xs generalizing e with
  | nil => simpa using seed
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp valid
    refine ih _ rest ?_
    rcases seed with prev|⟨v,m,new⟩
    · exact .inl (consume _ _ yes (.inl prev))
    rcases List.mem_cons.mp m with rfl|here
    · exact .inl (consume _ _ yes (.inr new))
    · exact .inr ⟨v,here,new⟩

private theorem fill_one (g : Group) (env) (valid : NonemptyGroup g) (h : Present k env n ∨ Includes k n g) :
    Present k (fill env g) n := by
  unfold fill
  apply accumulate (fun v _ => placed (kind := k) (n := n) v) g.values _ valid
  exact h.imp (words g.frames env) id

theorem populated {imp : TypeEnv} (valid : ∀ g ∈ groups us, NonemptyGroup g)
    (empty : imp.records = {} ∧ imp.sums = {}) : Sized (populate imp (groups us)) := by
  intro kind n key_
  have final_ (origin : Origin kind us n) : Present kind (populate imp (groups us)) n :=
    accumulate fill_one _ _ valid (.inr (group_origin.mpr origin))
  rcases (supplied_keys kind n).mp key_ with prior|here
  · cases kind <;> simp [stored,Present,empty.1,empty.2] at *
  · exact final_ here

theorem documented_sizes (docs : Link.Documents graph) (ok : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : Sized front.checked.types := by
  have valid := linked docs ok ordinary
  obtain ⟨_,_,run⟩ := (invocation ok ordinary).run
  have eq := pipeline_values run
  change valueTypes front.checked.types = _ at eq
  intro mode n m
  have a (source) (eq : valueTypes front.checked.types = valueTypes source) (size : Sized source) : Present mode front.checked.types n := by
    have left : stored mode (valueTypes front.checked.types) n := by cases mode <;> exact m
    rw [eq] at left
    have old : stored mode source n := by cases mode <;> exact left
    have raw := size _ _ old
    have yes : Present mode (valueTypes source) n := by cases mode <;> exact raw
    rw [←eq] at yes
    cases mode <;> exact yes
  exact a _ eq (populated valid ⟨rfl,rfl⟩)

end ViveProofs.Surface.Layout.Representation
