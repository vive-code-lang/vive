-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Division
import ViveProofs.ABI.Mapped.Bodies.Retention
import ViveProofs.ABI.Mapped.Bodies.Values
import ViveProofs.Renderer.Words.Division

/-! Execute the parsed division fragment in the scalar part of the
host frame, then recover every live source cell on the taken edge.
The logical frame always records both results on success. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Body (Vars Cells Space physical recover put)
open Renderer.Words.Division
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}

private theorem writable (vs : Vars) (i : Nat) (c : Cells) :
    Room vs.address (physical vs c) (destination vs i) := by
  intro v found
  obtain ⟨ty,addr,decl⟩ := located found
  exact ⟨ty,(c i).bind Body.payload,by simp [physical,addr,decl]⟩

private def stored (vs : Vars) (s : Cells) (dst : Nat) (value : UInt64) :=
  if (destination vs dst).isSome then put s dst (.word value) else s

private theorem saved (vs : Vars) (dst : Nat) (c : Cells) (t : Vive.C.Scalar.Store) (n : UInt64) :
    recover c (save t vs.address (destination vs dst) n) = stored vs (recover c t) dst n := by
  cases var : destination vs dst with
  | none => simp [stored,var,save]
  | some v =>
    obtain ⟨_,addr,_⟩ := located var
    funext i
    by_cases same : i = dst
    · subst i
      simp [stored,var,recover,save,Renderer.Workers.writeVar,Vive.C.Scalar.put,addr,put,Renderer.intWord_nat]
    · simp [stored,var,recover,save,Renderer.Workers.writeVar,Vive.C.Scalar.put,addr,put,same,Ne.symm same]

private theorem written (current : Holds schema space mem r c s) (room : dst < s.size) (n : UInt64) :
    Holds schema space mem (delivered vs r dst) (stored vs c dst n) (s.set! dst (some (.word n))) := by
  unfold delivered stored
  split
  · exact current.overwrite room .word
  · exact current.lost _

theorem divide_step {w : Context} (path : Path w policy pc s) (size : s.size = w.proc.decl.slots.length)
    (current : Holds schema space mem r c s) (rule : Divides w pc r q rem x y ok fail f) :
    ∃ flag next cells,
      runOp policy s mem (.divmod q rem x y) = .ok ⟨flag,next,mem⟩ ∧
      (Body.Block.fragment f).execute space c w.worker.vars = some ⟨Vive.C.label (if flag then ok else fail),cells⟩ ∧
      w.active (if flag then ok else fail) ∧ next.size = w.proc.decl.slots.length ∧
      Holds schema space mem (w.row (if flag then ok else fail)) cells next := by
  let vs := w.worker.vars
  obtain ⟨width,hx,hy,dq,dr,yes,no,syntax_⟩ := rule
  generalize Vive.C.Scalar.Divmod.small f = narrow at width syntax_
  obtain ⟨l,left,more⟩ := Option.bind_eq_some.mp syntax_
  obtain ⟨t,right,eq⟩ := Option.bind_eq_some.mp more
  cases Option.some.inj eq
  obtain ⟨a,_,rx⟩ := current.word hx
  obtain ⟨b,_,ry⟩ := current.word hy
  obtain ⟨_,visit⟩ := path.visit
  have ev := worker_eval_of (ok := Vive.C.label ok) (fail := Vive.C.label fail)
    (limits (w.words.get.upper_on_visit visit) width rx ry) (writable vs q c) (writable vs rem c) (compatible ry)
    (fun _ => operand current hx left rx) (fun _ => operand current hy right ry)
  dsimp only [vs] at ev
  by_cases zero : b = 0
  · refine ⟨false,s,c,?_,?_,no.1,size,current.restrict no.2⟩
    · simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure]
    · simp [Body.Block.execute,ev,effect,zero,Body.recovered]
  have i : q < s.size := size ▸ dq.1
  have j : rem < s.size := size ▸ dr.1
  have qu : Holds schema space mem _ _ _ := written (vs := vs) current i (a/b)
  have result : Holds schema space mem _ _ _ := written (vs := vs) (dst := rem) qu (by simpa using j) (a%b)
  refine ⟨true,_,_,?_,?_,yes.1,by simpa using size,result.restrict yes.2⟩
  · simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure]
  · simp [vs,Body.Block.execute,ev,effect,zero,dest,saved,Body.recovered]

end ViveProofs.ABI.Mapped.Bodies
