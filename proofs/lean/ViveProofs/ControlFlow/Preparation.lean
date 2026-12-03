-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Spans
import ViveProofs.Diagnostics.Preparation

/-! Operand preparation emits a line for each source PC. The label
    relocation accounts for the added literal initialization prelude. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check Elaboration

private theorem literal {b : Builder} (hit : b.literal d site token = .ok value) :
    value.1.lines = b.lines := by
  obtain ⟨out,name⟩ := value
  change out.lines = b.lines
  unfold Builder.literal at hit
  repeat' first
    | exact (Prod.mk.inj (Except.ok.inj hit)).1 ▸ rfl
    | obtain ⟨_,_,hit⟩ := Result.bind_ok hit
    | split at hit
    | contradiction

private theorem unchanged {xs : List α} {step : α → β → Result (ForInStep β)}
    (lines : β → Array Line) (ok : forIn xs init step = .ok out)
    (each : ∀ x v, Result.Ensures (Yields (fun w => lines w = lines v)) (step x v)) :
    lines out = lines init := by
  apply progress (i := 0) (fun _ w => lines w = lines init) rfl ok
  intro _ x v prior
  have h := each x v
  rw [prior] at h
  exact h

private theorem either {p : Prop} [Decidable p] (yes : Result.Ensures post x) (no : Result.Ensures post y) :
    Result.Ensures post (if p then x else y) := by split <;> assumption

local macro "preserves" : tactic => `(tactic|
  dsimp only <;> repeat' first
    | rfl
    | apply literal; assumption
    | apply Result.ensures_bind.mpr
    | apply (Result.ensures_pure _).mpr
    | apply either
    | exact Result.ensures_throw _
    | intro _
    | simp only [Yields]
    | split)

private theorem call (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) :
    b.lines.size < out.lines.size := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  dsimp only at hit
  split at hit
  case' h_3 =>
    obtain ⟨_,_,hit⟩ := Result.bind_ok hit
    obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  all_goals
    obtain ⟨⟨key,spelled⟩,named,rest⟩ := Result.bind_ok hit
    obtain ⟨callee,found,rest⟩ := Result.bind_ok rest
    obtain ⟨tokens,bound,rest⟩ := Result.bind_ok rest
    obtain ⟨state,first,rest⟩ := Result.bind_ok rest
    obtain ⟨firstB,bounds⟩ := state
    have initial := unchanged (fun v => v.1.lines) first (by
      rintro ⟨token,formal⟩ ⟨builder,targets⟩
      preserves)
    obtain ⟨ops,got,rest⟩ := Result.bind_ok rest
    obtain ⟨types,typed,rest⟩ := Result.bind_ok rest
    obtain ⟨args,second,rest⟩ := Result.bind_ok rest
    obtain ⟨actuals,secondB,loans,drops,targets⟩ := args
    have carried := unchanged (fun v => v.2.1.lines) second (by
      rintro ⟨⟨operand,formal⟩,pos⟩ ⟨as_,work,stored,ds,ns⟩
      preserves)
    obtain ⟨finalB,third,rest⟩ := Result.bind_ok rest
    have final := unchanged (fun v => v.lines) third (by
      intro token builder
      preserves)
    obtain ⟨op,selected,done⟩ := Result.bind_ok rest
    have eq : finalB.lines = b.lines := final.trans (carried.trans initial)
    rw [←eq]
    dsimp only at done
    repeat' first
      | cases Except.ok.inj done; simp [Builder.addLine] <;> omega
      | obtain ⟨_,_,done⟩ := Result.bind_ok done
      | split at done
      | contradiction

private theorem line_grows (hit : prepareLine p scope methods d visible names b pc site = .ok out) :
    b.lines.size < out.lines.size := by
  unfold prepareLine at hit
  obtain ⟨inv,_,rest⟩ := Result.bind_ok hit
  cases inv with
  | some v =>
    exact call (by simpa only [bind_pure] using rest)
  | none =>
    simp only [pure_bind] at rest
    obtain ⟨state,run,rest⟩ := Result.bind_ok rest
    obtain ⟨ready,line⟩ := state
    have keep := unchanged (fun v => v.1.lines) run (by
      rintro i ⟨builder,site⟩
      preserves)
    obtain ⟨⟨places,ln⟩,_,done⟩ := Result.bind_ok rest
    have same : ready.lines = b.lines := keep
    cases Except.ok.inj done
    simp [Builder.addLine,same]

open Diagnostics in
private theorem positions (n : Nat)
    (ok : Instructions.prior (Preparation.step p scope methods d names) d.body
      (Preparation.initial d) n = .ok (last,starts)) :
    Starts starts n last.lines.size := by
  induction n generalizing last starts with
  | zero => cases ok; exact Starts.empty _
  | succ i ih =>
    rw [Instructions.prior_next] at ok
    obtain ⟨⟨b,xs⟩,before,one⟩ := Result.bind_ok ok
    obtain ⟨buf,read,result⟩ := Result.bind_ok one
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj result)
    exact (ih before).push (line_grows (explained read))

theorem start_offsets (ok : prepareLines p scope methods d names = .ok (last,starts)) :
    Starts starts d.body.size last.lines.size := by
  rw [Diagnostics.Preparation.read_eq, Diagnostics.Instructions.fold_eq] at ok
  exact positions _ ok

private theorem finished (d : Proc) (b : PlaceOperands.Builder) (names : Std.HashSet String) (lines : Array Line) :
    let out := PlaceOperands.finish d b names lines
    out.body.size = lines.size ∧ out.labels = d.labels := by
  by_cases h : b.plan.products.isEmpty <;> simp [PlaceOperands.finish,Id.run,h]

theorem prepared (start : Labelled d) (ok : prepare p scope methods d names = .ok built) : Labelled built.decl := by
  unfold prepare at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨b,index⟩,mapped,ok⟩ := Result.bind_ok ok
    have points := start_offsets mapped
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [pure_bind] at ok
    cases Except.ok.inj ok
    let locs := d.labels.map fun (l,i) => (l,b.initializers.size + index[i]?.getD (b.lines.size+(i-d.body.size)))
    let dest := {d with labels := locs}
    let out := PlaceOperands.finish dest b.toBuilder names (b.initializers ++ b.lines)
    change Labelled out
    obtain ⟨width,labels⟩ := finished dest b.toBuilder names (b.initializers ++ b.lines)
    change out.body.size = _ at width
    change out.labels = locs at labels
    constructor
    · rw [width,Array.size_append]
      have := points.count
      have := start.entry
      omega
    · intro x hx
      rw [labels] at hx
      obtain ⟨⟨l,i⟩,old,rfl⟩ := List.mem_map.mp hx
      have valid := start.labels (l,i) old
      have indexOk : i < index.size := points.size.symm ▸ valid
      rw [width,Array.size_append]
      simpa [indexOk] using points.positions _ (Array.getElem_mem indexOk)
  · cases Except.ok.inj ok; exact start

end ViveProofs.ControlFlow
