-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Generation
import ViveProofs.Inference.Headers.Prepared
import ViveProofs.Inference.Templates.Substitution

/-! The initial lexical scope comes from the last registered same-name declaration, or the header of a freshly instantiated template. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Persistence (signature)
open ViveProofs.Effects.Generation (Sequence infer_row)

def written (f : FunctionDecl) := f.params.toList.map (·.name)

inductive Registration (ws : Array Work) (ts : Std.HashMap String NumericTemplate) (w : Work) : List Token → Prop where
  | ordinary (mem : w ∈ ws) (selected : Headers.authored ws.toList w.decl.name.text = some src) :
      Registration ws ts w (written src.function)
  | instance_ {key : String} (hit : ts[key]? = some t) (path : w.path = t.path)
      (spec : Inference.Templates.Instance t arg w.decl.name.text w.decl) :
      Registration ws ts w (written w.function)

theorem Registration.own (r : Registration ws ts w ps) (unique : Headers.UniqueNames ws) : ps = written w.function := by
  cases r with
  | ordinary mem selected => rw [Headers.authored_name unique mem] at selected; cases selected; rfl
  | instance_ => rfl

theorem signature_eq (hit : q.signatures[w.decl.name.text]? = some sig) : signature q w = sig := by
  unfold signature
  rw [Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default, Std.HashMap.getD_eq_getD_getElem?, hit]
  rfl

private theorem prepared_header (prep : prepare ws env ext ts = .ok checker) (mem : w ∈ ws) :
    Registration ws ts w (names (signature checker.problem w)) := by
  have exists_ : ∃ src, Headers.authored ws.toList w.decl.name.text = some src := by
    cases found : Headers.authored ws.toList w.decl.name.text with
    | none => exact ((List.find?_eq_none.mp found) w (by simpa using mem) (by simp)).elim
    | some s => exact ⟨s,rfl⟩
  obtain ⟨src,selected⟩ := exists_
  have h := congrFun (Headers.prepared prep).rows w.decl.name.text
  simp only [Headers.planned, selected, Option.map_some, Option.some_or, Headers.index] at h
  obtain ⟨sig,hit,layout⟩ := Option.map_eq_some.mp h
  have args := congrArg (fun plan : Headers.Plan => plan.inputs.map (·.1)) layout
  have tokens : names sig = written src.function := by
    simpa [Headers.layout,Headers.describe,Headers.source,Headers.sourceParameter,Function.comp_def,names,written] using args
  rw [signature_eq hit, tokens]
  exact .ordinary mem selected

private theorem chosen (args : Headers.Chosen s fields slots t) : slots.map Prod.fst = fields.map Prod.fst := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,ih]

theorem formals_names (ok : Reads (Elaboration.formals w) q sig z) : names sig = written w.function := by
  obtain ⟨_,args,_⟩ := (Headers.formals_ok ok).1
  simpa [Headers.source,Headers.sourceParameter,Function.comp_def,names,written] using chosen args

def Registered (ws : Array Work) (ts : Std.HashMap String NumericTemplate) (row : Inferred) :=
  row.work.decl.value = .function row.work.function ∧ ∃ q z, Reads (infer row.work) q row z ∧
    Registration ws ts row.work (names (signature q row.work))

theorem registered (h : Reads (infer w) q row z) (shape : w.decl.value = .function w.function)
    (input : Registration ws ts w (names (signature q w))) : Registered ws ts row := by
  have same := (infer_row h).source
  rw [←same] at h shape input
  exact ⟨shape,q,z,h,input⟩

private theorem infer_headers (reads : Sequence infer xs q ys z) (prep : prepare ws env ext ts = .ok checker)
    (before_ : q.signatures = checker.problem.signatures) (subset : xs ⊆ ws.toList)
    (shapes : ∀ w ∈ ws, w.decl.value = .function w.function) : ∀ row ∈ ys, Registered ws ts row := by
  induction reads with
  | nil => simp
  | cons head _ ih =>
    intro row mem
    cases mem with
    | head =>
      have m := Array.mem_toList.mp (subset (.head _))
      apply registered head (shapes _ m)
      simpa only [signature,before_] using prepared_header prep m
    | tail _ tail =>
      exact ih (((Persistence.infer_keeps _).success head).signatures.trans before_) (fun _ m => subset (.tail _ m)) _ tail

theorem ordinary (prep : prepare ws env ext ts = .ok checker)
    (input : Reads (privateInputs ds) checker.problem () q) (run : Reads (ws.mapM infer) q rows z)
    (shapes : ∀ w ∈ ws, w.decl.value = .function w.function) : ∀ row ∈ rows, Registered ws ts row :=
  fun r m => infer_headers (Sequence.array run) prep ((Persistence.privateInputs_keep _).success input).signatures
    (fun _ h => h) shapes r (Array.mem_toList.mpr m)

end ViveProofs.Inference.Origins
