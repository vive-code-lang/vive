-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.CallStages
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

private theorem call (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) :
    b.lines.size < out.lines.size := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,named,rest⟩ := Result.bind_ok hit
  obtain ⟨callee,found,rest⟩ := Result.bind_ok rest
  obtain ⟨tokens,bound,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := Result.bind_ok rest
  have initial : firstB.lines = b.lines := by
    apply bindNames_keeps first (fun s => s.lines = b.lines) rfl
    exact fun prior used _ => (literal used).trans prior
  obtain ⟨ops,got,rest⟩ := Result.bind_ok rest
  obtain ⟨types,typed,rest⟩ := Result.bind_ok rest
  obtain ⟨filled,second,rest⟩ := Result.bind_ok rest
  have carried : filled.builder.lines = firstB.lines := by
    apply materialize_keeps second (fun args => args.builder.lines = firstB.lines) rfl
    intro args pos op mode prior
    cases op
    case' place => cases mode
    all_goals dsimp only [CallArgs.issue,CallArgs.unused,CallArgs.push]
    all_goals repeat' first | exact prior | split
  obtain ⟨finalB,third,rest⟩ := Result.bind_ok rest
  have final := rebindResults_keeps third (fun v => v.lines = filled.builder.lines) rfl (fun _ _ _ h => h)
  obtain ⟨op,selected,done⟩ := Result.bind_ok rest
  have eq : finalB.lines = b.lines := final.trans (carried.trans initial)
  rw [←eq]
  cases Except.ok.inj done
  simp [Builder.addLine]; omega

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
    have same : ready.lines = b.lines := by
      apply Result.forIn_inv run (fun st => st.1.lines = b.lines) rfl
      rintro i _ ⟨builder,ln⟩ _ prior ok
      obtain ⟨⟨_,_⟩,read,done⟩ := Result.bind_ok ok
      cases Except.ok.inj done
      exact (literal read).trans prior
    obtain ⟨⟨places,ln⟩,_,done⟩ := Result.bind_ok rest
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

private theorem finished (d : Proc) (b : PlaceOperands.Builder) (lines : Array Line) :
    let out := (PlaceOperands.finish d b lines).decl
    out.body.size = lines.size ∧ out.labels = d.labels := by
  by_cases h : b.plan.products.isEmpty <;> simp [PlaceOperands.finish,Id.run,h]

theorem prepared (start : Labelled d) (ok : prepare p scope methods d names = .ok built) : Labelled built.decl := by
  unfold prepare at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨b,index⟩,mapped,ok⟩ := Result.bind_ok ok
    have points := start_offsets mapped
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    let locs := d.labels.map fun (l,i) => (l,b.initializers.size + index[i]?.getD (b.lines.size+(i-d.body.size)))
    let dest := {d with labels := locs, locals := names.originals d}
    let out := (PlaceOperands.finish dest b.toBuilder (b.initializers ++ b.lines)).decl
    change Labelled out
    obtain ⟨width,labels⟩ := finished dest b.toBuilder (b.initializers ++ b.lines)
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
