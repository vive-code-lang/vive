-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.ExpressionResults
import Vive.Core.Result.Lists

/-! Successful expression inference only updates existing result slots.
    The original header and source site survive every dependency retry. -/
namespace ViveProofs.Parser.Family.Loader
open Vive.Source (FrameSource ExpressionTypes resolveExpressions)
open Vive.Source.Bodies (Headers)
open Vive.Surface.Frame.Logical (Header)
open Vive.Core.Result (bind_ok forIn_inv)
open Std (HashMap)

abbrev Frames := HashMap String FrameSource

inductive Retyped (original : Header) : Header → Prop where
  | original : Retyped original original
  | inferred (prior : Retyped original h)
      (result : h.inferExpression file shapes calls tables codes = .ok ty) :
      Retyped original (h.withResultType ty)

theorem Retyped.point (h : Retyped a b) :
    b.declaration.header.file = a.declaration.header.file ∧
      b.declaration.header.number = a.declaration.header.number ∧
      b.declaration.header.column = a.declaration.header.column := by
  induction h with
  | original => exact ⟨rfl,rfl,rfl⟩
  | inferred _ _ ih => exact ih

def Tracking (raw updated : Headers) :=
  ∀ row : Nat, Option.Rel Retyped raw[row]? updated[row]?

theorem Tracking.refl : Tracking headers headers := by
  intro key
  cases headers[key]? with
  | none => exact .none
  | some _ => exact .some .original

theorem Tracking.infer {row : Nat} (tracked : Tracking base headers)
    (ok : headers[row]!.inferExpression file shapes calls tables codes = .ok ty) :
    Tracking base (headers.modify row fun _ => headers[row]!.withResultType ty) := by
  intro n
  rw [HashMap.getElem?_modify]
  split
  · rename_i e
    cases eq_of_beq e
    have old := tracked row
    cases found : headers[row]? with
    | none => simpa [found] using old
    | some h =>
      simp only [HashMap.getElem!_eq_get!_getElem?,found,Option.get!_some,Option.map_some] at ok ⊢
      rw [found] at old
      generalize base[row]? = start at old ⊢
      cases old with | some prior => exact .some (prior.inferred ok)
  · exact tracked n

private def Batch (base : Frames) (project : α → Headers) (rows : List (String × α)) :=
  ∀ p ∈ rows, ∃ s, base[p.1]? = some s ∧ s.inferred ≠ [] ∧ Tracking s.headers (project p.2)

private theorem Batch.add (known : Batch base project rows) (hit : base[file]? = some raw) (active : raw.inferred ≠ [])
    (ok : Tracking raw.headers (project item)) : Batch base project ((file,item) :: rows) := by
  intro p mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact ⟨raw,hit,active,ok⟩
  · exact known _ earlier

private theorem queue (base : Frames) : Batch base FrameSource.headers (base.fold (fun batch file p =>
    if p.inferred.isEmpty then batch else (file,p) :: batch) []) := by
  rw [HashMap.fold_eq_foldl_toList]
  apply List.foldlRecOn (motive := Batch base FrameSource.headers)
  · simp [Batch]
  · rintro batch known ⟨file,p⟩ mem
    split
    · exact known
    · rename_i active
      exact known.add (HashMap.mem_toList_iff_getElem?_eq_some.mp mem) (mt List.isEmpty_iff.mpr active) .refl

private theorem inferred (ok : resolveExpressions imports pending done templates = .ok answer)
    (waiting : Batch base FrameSource.headers pending) (past : Batch base ExpressionTypes.headers done) :
    Batch base ExpressionTypes.headers answer.1 := by
  induction pending,done,templates using Vive.Source.resolveExpressions.induct with
  | case1 pending done templates retry =>
    rw [Vive.Source.resolveExpressions.eq_1] at ok
    obtain ⟨⟨results,next_,_,_⟩,walk,ok⟩ := bind_ok ok
    have kept : Batch base ExpressionTypes.headers results ∧ Batch base FrameSource.headers next_ := by
      refine forIn_inv walk (fun s => Batch base ExpressionTypes.headers s.1 ∧ Batch base FrameSource.headers s.2.1)
        ⟨past,by simp [Batch]⟩ ?_
      rintro ⟨file,s⟩ mem ⟨prev,next,_,_⟩ after_ ⟨out,work⟩ step
      obtain ⟨raw,hit,active,tracks⟩ := waiting _ mem
      obtain ⟨_,_,step⟩ := bind_ok step
      obtain ⟨⟨calls,headers,_,rest,_⟩,scan,step⟩ := bind_ok step
      have typed : Tracking raw.headers headers := by
        refine forIn_inv scan (fun x => Tracking raw.headers x.2.1) tracks ?_
        rintro row _ ⟨current,record,_,_,_⟩ after_ before update
        dsimp only at update
        split at update
        · cases Except.ok.inj update; exact before
        · rename_i ty found
          split at update <;> cases Except.ok.inj update <;> exact before.infer found
      dsimp only at step
      split at step
      · cases Except.ok.inj step; exact ⟨out.add hit active typed,work⟩
      · cases Except.ok.inj step; exact ⟨out,work.add hit active typed⟩
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok; exact kept.1
    simp only [pure_bind] at ok
    split at ok
    · exact retry _ _ _ (by assumption) ok kept.2 kept.1
    · contradiction

inductive Updated (original : FrameSource) : FrameSource → Prop where
  | same : Updated original original
  | resolved {types : ExpressionTypes} (pending : original.inferred ≠ [])
      (trace : Tracking original.headers types.headers) : Updated original (original.typed types)

theorem Updated.expansion (h : Updated x y) : y.expansion = x.expansion := by cases h <;> rfl

theorem Updated.complete (h : Updated x y) (complete : x.inferred = []) : y = x := by
  cases h
  · rfl
  · contradiction

theorem Updated.header {n : Nat} (changed : Updated raw p) (hit : p.headers[n]? = some h) :
    ∃ x, raw.headers[n]? = some x ∧ Retyped x h := by
  cases changed with
  | same => exact ⟨h,hit,.original⟩
  | resolved _ track =>
    simp only [FrameSource.typed] at hit
    have from_ := track n
    rw [hit] at from_
    generalize raw.headers[n]? = original at from_ ⊢
    cases from_ with | some proof => exact ⟨_,rfl,proof⟩

private def Retains (base updated : Frames) :=
  ∀ (key : String) p, updated[key]? = some p → ∃ raw, base[key]? = some raw ∧ Updated raw p

theorem updated {base : Frames} {key : String} {results : List (String × ExpressionTypes)}
    (ok : resolveExpressions imports (base.fold (fun batch file p =>
      if p.inferred.isEmpty then batch else (file,p) :: batch) []) = .ok (results,private_))
    (hit : (results.foldl (fun frames (file,types) => frames.modify file (·.typed types)) base)[key]? = some p) :
    ∃ raw, base[key]? = some raw ∧ Updated raw p := by
  have all := inferred ok (queue base) (by simp [Batch])
  apply (show Retains base _ from ?_) key p hit
  apply List.foldlRecOn (motive := Retains base)
  · exact fun _ _ same => ⟨_,same,.same⟩
  rintro current kept ⟨file,types⟩ saved k value at_
  rw [HashMap.getElem?_modify] at at_
  split at at_
  · rename_i self
    cases eq_of_beq self
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some.mp at_
    obtain ⟨raw,orig,prior⟩ := kept _ _ read
    obtain ⟨_,same,pending,trace⟩ := all _ saved
    cases Option.some.inj (orig.symm.trans same)
    refine ⟨_,orig,?_⟩
    cases prior <;> exact .resolved (types := types) pending trace
  · exact kept _ _ at_

end ViveProofs.Parser.Family.Loader
