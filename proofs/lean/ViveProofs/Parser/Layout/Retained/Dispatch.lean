-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Capture
import ViveProofs.Compiler.Catalog

/-! A successful read with logical exits selects a retained logical
    definition. Window selection can redirect the lookup to an
    original worker and attach a projection to its source. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)

def next : ForInStep α → α
  | .done x | .yield x => x

theorem each {xs : List α} {f : α → β → Result (ForInStep β)} (run : forIn xs start f = .ok stop)
    (P : β → Prop) (initial : P start)
    (keep : ∀ x ∈ xs, ∀ s, P s → ∀ step, f x s = .ok step → P (next step)) : P stop := by
  induction xs generalizing start with
  | nil => cases run; exact initial
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step,hit,run⟩ := bind_ok run
    have mid := keep x (by simp) start initial step hit
    cases step with
    | done v => cases run; exact mid
    | yield v => exact ih run mid (fun y h => keep y (List.mem_cons_of_mem _ h))

def Logical (s : Frame.Source) := s.body.logical.isSome = true

theorem direct (ok : directSource schemas env file proc snapshot resolve = .ok (some (.framed s)))
    (logical : Logical s) : Captured snapshot file proc env.codes resolve s := by
  unfold directSource at ok
  obtain ⟨item,hit,ok⟩ := bind_ok ok
  cases item with
  | some a =>
    cases ok
    obtain ⟨_,eq,origin⟩ := lookup hit
    cases eq
    exact origin
  | none =>
    dsimp only at ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨⟨unit,blocks⟩,_,ok⟩ := bind_ok ok
      dsimp only at ok
      obtain ⟨r,frames,ok⟩ := bind_ok ok
      have no : r.fst ≠ some (some (.framed s)) := by
        rw [←Array.forIn_toList] at frames
        refine each frames (fun r => r.fst ≠ some (some (.framed s))) (by simp) ?_
        rintro ⟨d,ts,shapes⟩ _ prev _ step got
        dsimp only at got
        obtain ⟨sig,_,got⟩ := bind_ok got
        split at got
        · obtain ⟨parent,b,got⟩ := bind_ok got
          cases got
          intro same
          cases same
          have eq := (bound b).body
          unfold Logical at logical
          rw [eq] at logical
          cases logical
        · cases got
          exact fun x => Option.noConfusion x
      split at ok
      · obtain ⟨_,_,ok⟩ := bind_ok ok
        split at ok
        · cases ok
        · obtain ⟨_,_,ok⟩ := bind_ok ok
          obtain ⟨bodies,_,ok⟩ := bind_ok ok
          split at ok
          · simp [pure,Except.pure] at ok
          · cases ok
      · rename_i value picked
        cases ok
        exact False.elim (no picked)
    · cases ok

def Requested (key : String) (s : Frame.Source) (proc : String) :=
  proc = key ∨ ∃ b d, s.slice? = some b ∧ b.original? = some d ∧ d.name = proc

theorem projection {fetch : String → (String → Option String) → Result (Option Authored)}
    (ok : withProjection names index q fetch = .ok (some (.framed s))) (logical : Logical s) :
    ∃ proc resolve worker, Requested q.decl.name s proc ∧ Logical worker ∧ bare worker = bare s ∧
      fetch proc resolve = .ok (some (.framed worker)) := by
  unfold withProjection at ok
  split at ok
  · rename_i b has
    split at ok
    · rename_i original backed
      obtain ⟨item,hit,ok⟩ := bind_ok ok
      split at ok
      · rename_i worker
        cases ok
        exact ⟨_,_,worker,.inr ⟨b,original,rfl,backed,rfl⟩,logical,rfl,hit⟩
      · cases ok
      · cases ok
    · cases ok
      cases logical
  · exact ⟨_,_,s,.inl rfl,logical,rfl,ok⟩

end ViveProofs.Parser.Layout.Retained
