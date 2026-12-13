-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Materialization
import ViveProofs.CoreSyntax.Policy.Transport.Record
import ViveProofs.CoreSyntax.Policy.Transport.Choice

/-! The resolver binds one actual for each selected input. It emits
    the invocation after the preparation rows for those actuals, at
    the index inserted into its call plan, with the original policy. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check Elaboration

private theorem retained (kept : Retained b c) : stream c = stream b := by
  rw [stream,stream,kept.lines,kept.calls]

theorem literal {b : Builder} (run : b.literal d site token = .ok pair) : stream pair.1 = stream b :=
  retained (literal_keeps run)

theorem Extends.line (b : Builder) (line) : Extends (stream b) (stream (b.addLine line)) :=
  ((stream b).appending b.before).trans (((stream b).append b.before).pushing line)

private theorem put (b : Builder) (site : Line) (same : metadata site = metadata original) (h : original.content.call? = .ok (some request))
    (operands) (cleanup : Bool) (op : Op) :
    let inv := sent request operands cleanup
    Issued (stream b) (stream {(b.addLine {site with content := .invoke inv}) with
      calls := b.calls.insert (b.lines.size + b.before.size) (op,inv.edge)}) original op := by
  let inv := sent request operands cleanup
  have payload : Written original {site with content:=.invoke inv} inv.edge := ⟨same,request,operands,cleanup,h,rfl,rfl⟩
  simpa only [stream,Stream.add,Stream.append,Array.size_append,Builder.addLine] using
    added (stream b) b.before op payload

private theorem projected (layout : Materialization.Layout base size pairs xs) (pos : Nat) :
    Types.Each Arguments.Projected (pairs.zipIdx pos) xs := by
  induction layout generalizing pos with
  | nil => exact .nil
  | cons place _ ih =>
    refine .cons ?_ (ih (pos+1))
    cases place with
    | whole => exact .whole
    | direct | loan => exact .carry

theorem invocation_as {frames : Frames visible d} (same : metadata ln = metadata original) (orig_ : original.content.call? = .ok (some inv)) (ok : prepareCall p scope methods d visible b ln pc inv matches_ frames = .ok out) :
    ∃ c : Choice p scope methods d ln inv, Issued (stream b) (stream out) (annotated c.decl original) c.op := by
  unfold prepareCall at ok
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,ts⟩,picked,rest⟩ := Result.bind_ok ok
  have word := named picked
  obtain ⟨callee,lookup,rest⟩ := Result.bind_ok rest
  obtain ⟨inputs,bound,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨start,names⟩,args,rest⟩ := Result.bind_ok rest
  simp only [bindNames,DeclaredSlots.eq_direct frames.declared,Vive.Analysis.Indexed.foldPairsM_unindexed] at args
  obtain ⟨first,staged⟩ := Arguments.gathered (fun v => stream v.1) (fun v => v.2)
    (Arguments.Input p.records d ln callee) args rfl (by
      rintro ⟨token,formal⟩ ⟨prior,bound_⟩ next read
      dsimp only at read
      split at read <;> simp only [bind_assoc,pure_bind] at read
      · rename_i skip
        have n := eq_of_beq (Bool.and_eq_true_iff.mp skip).1
        subst token
        cases Except.ok.inj read
        exact ⟨_,none,rfl,rfl,rfl,.omitted⟩
      · obtain ⟨⟨filled,t⟩,used,read⟩ := Result.bind_ok read
        obtain ⟨⟨places,n⟩,hit,read⟩ := Result.bind_ok read
        cases Except.ok.inj read
        simp only [Std.HashSet.contains_ofList] at hit
        exact ⟨_,some (n ++ (splitActual token).2),rfl,literal used,rfl,.place prior used hit⟩)
  obtain ⟨operands,read,rest⟩ := Result.bind_ok rest
  simp only [Frames.operands,Frames.actual_eq] at read
  obtain ⟨inferred,types,rest⟩ := Result.bind_ok rest
  rw [Frames.read_eq] at types
  obtain ⟨filled,places,rest⟩ := Result.bind_ok rest
  obtain ⟨frame,layout⟩ := Materialization.layout places
  have sameRows := retained frame.toRetained
  have issued := projected layout 0
  obtain ⟨final,links,rest⟩ := Result.bind_ok rest
  have last := rebindResults_keeps links (fun v => stream v = stream b) (sameRows.trans first) (fun _ _ _ h => h)
  obtain ⟨op,chosen,done⟩ := Result.bind_ok rest
  rw [Frames.read_eq] at chosen
  obtain ⟨target,tys,selected,rfl⟩ := resolved chosen
  refine ⟨⟨key,ts,callee,inputs,inferred,filled.actuals.toList,target,tys,word,Result.of_mapError lookup,bound,
    ⟨_,_,_,staged,Arguments.indices read,types,issued⟩,selected,_,chosen⟩,?_⟩
  change Issued (stream b) (stream out) (annotated callee original) (operation target tys filled.actuals.toList)
  rw [←last]
  cases Except.ok.inj done
  have notes : metadata (annotated callee ln) = metadata (annotated callee original) :=
    congrArg (annotated callee) same
  exact (put final (annotated callee ln) notes orig_ _ _ _).appended (Stream.appending _ _)

/-- A caller can supply its invocation separately from the source
    row used for diagnostics. The prepared row represents that input. -/
theorem invocation {frames : Frames visible d} (ok : prepareCall p scope methods d visible b ln pc inv matches_ frames = .ok out) :
    ∃ c : Choice p scope methods d ln inv, Issued (stream b) (stream out) (annotated c.decl {ln with content := .invoke inv}) c.op :=
  invocation_as (original:={ln with content := .invoke inv}) rfl rfl ok

end ViveProofs.CoreSyntax.Policy.Transport
