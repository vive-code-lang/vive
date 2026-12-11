-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Arguments
import ViveProofs.CoreSyntax.Policy.Transport.Record
import ViveProofs.CoreSyntax.Policy.Transport.Arguments.Index
import ViveProofs.Diagnostics.SourceRows.Origin

/-! The resolver binds one actual for each selected input. It emits
    the invocation after the preparation rows for those actuals, at
    the index inserted into its call plan, with the original policy. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check Elaboration
open ControlFlow (Yields progress)
open Diagnostics.SourceRows (loop)

theorem literal {b : Builder} (run : b.literal d site token = .ok pair) : stream pair.1 = stream b := by
  unfold Builder.literal at run
  repeat' first
    | cases Except.ok.inj run; rfl
    | obtain ⟨_,_,run⟩ := Result.bind_ok run
    | split at run
    | contradiction

private theorem count {f : α → Result β} {xs : List α} (ok : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,rest⟩ := Result.bind_ok ok
    obtain ⟨_,tail,done⟩ := Result.bind_ok rest
    cases Except.ok.inj done
    simp [ih tail]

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

private def cleaning (base : Builder) (drop : Bool) (rows : Array Line)
    (dest : Option String) (jump : Bool) (loc : String) : Result Builder := do
  let mut b := base
  if drop then
    b := {b with lines := b.lines ++ rows}
    if let some label := dest then
      if jump then b := b.addLine {location := loc,content := ["jump",label]}
  return b

private theorem cleaned (ok : cleaning base drop rows dest jump loc = .ok out) :
    Extends (stream base) (stream out) := by
  let more := {base with lines := base.lines ++ rows}
  have append_ : Extends (stream base) (stream more) := (stream base).appending rows
  cases drop
  · cases Except.ok.inj ok; exact .refl _
  cases dest
  · cases Except.ok.inj ok; exact append_
  cases jump
  · cases Except.ok.inj ok; exact append_
  cases Except.ok.inj ok
  exact append_.trans (.line more _)

theorem invocation_as {frames : Frames visible} (same : metadata ln = metadata original) (orig_ : original.content.call? = .ok (some inv)) (ok : prepareCall p scope methods d visible b ln pc inv matches_ frames = .ok out) :
    ∃ c : Choice p scope methods d ln inv, Issued (stream b) (stream out) original c.op := by
  unfold prepareCall at ok
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨key,ts,word,rest⟩ := named ok
  obtain ⟨callee,lookup,rest⟩ := Result.bind_ok rest
  obtain ⟨inputs,bound,rest⟩ := Result.bind_ok rest
  have arity := (Call.bind_iff.mp bound).1
  obtain ⟨⟨start,names⟩,args,rest⟩ := Result.bind_ok rest
  obtain ⟨first,staged⟩ := Arguments.gathered (fun v => stream v.1) (fun v => v.2)
    (Arguments.Input p.records d ln callee) args rfl (by
      rintro ⟨token,formal⟩ ⟨prior,bound_⟩ next read
      dsimp only at read
      split at read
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
  have width : names.size = inputs.length := by simpa [arity] using Arguments.width staged
  obtain ⟨operands,read,rest⟩ := Result.bind_ok rest
  simp only [Frames.scope_eq] at read
  have os : operands.length = inputs.length := by simpa [width] using count read
  obtain ⟨inferred,types,rest⟩ := Result.bind_ok rest
  rw [callTypes_direct] at types
  obtain ⟨⟨actuals,middle,loans,drops,targets⟩,places,rest⟩ := Result.bind_ok rest
  have second := progress (i:=0) (fun i v => stream v.2.1 = stream b ∧ v.1.size = i) ⟨first,rfl⟩ places (by
    rintro i ⟨⟨operand,formal⟩,pos⟩ ⟨as_,work,stored,ds,ns⟩ ⟨keep,len⟩
    unfold Result.Ensures
    intro next read
    dsimp only at read
    repeat' first
      | cases Except.ok.inj read; exact ⟨keep,by simp [len]⟩
      | obtain ⟨_,_,read⟩ := Result.bind_ok read
      | split at read
      | contradiction)
  have length : actuals.toList.length = inputs.length := by simpa [os,arity] using second.2
  obtain ⟨final,links,rest⟩ := Result.bind_ok rest
  have last := loop (fun v => stream v = stream b) links second.1 (by
    intro token _ prev prior
    unfold Result.Ensures
    intro out read
    repeat' first
      | cases Except.ok.inj read; exact prior
      | obtain ⟨_,_,read⟩ := Result.bind_ok read
      | split at read
      | contradiction)
  obtain ⟨op,chosen,done⟩ := Result.bind_ok rest
  rw [resolveCall_direct] at chosen
  obtain ⟨target,tys,selected,rfl⟩ := resolved chosen
  refine ⟨⟨key,ts,callee,inputs,inferred,actuals.toList,target,tys,word,lookup,bound,⟨_,_,_,staged,Arguments.indices read,types⟩,length,selected,_,chosen⟩,?_⟩
  change Issued (stream b) (stream out) original (operation target tys actuals.toList)
  rw [←last]
  have extra := cleaned done
  exact (put final ln same orig_ _ _ _).appended extra

/-- A caller can supply its invocation separately from the source
    row used for diagnostics. The prepared row represents that input. -/
theorem invocation {frames : Frames visible} (ok : prepareCall p scope methods d visible b ln pc inv matches_ frames = .ok out) :
    ∃ c : Choice p scope methods d ln inv, Issued (stream b) (stream out) {ln with content := .invoke inv} c.op :=
  invocation_as (original:={ln with content := .invoke inv}) rfl rfl ok

end ViveProofs.CoreSyntax.Policy.Transport
