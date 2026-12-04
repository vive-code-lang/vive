-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Actions
import ViveProofs.Cost.Inlining.Bindings

/-! Argument binding allocates at most one name per charged slot. Each call allocates at most four continuation labels. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Source (Line Formal Declaration)
open Vive.Surface.Export Vive.Surface.Export.Inlining
open ViveProofs.Cost.Inlining (ran slots valueSlot values_le)
open Worklist (weight)

theorem bind_value (ln : Line) (b : Bindings) (arg : Formal × String) :
    Uses (bindFormal ln b arg) (valueSlot arg) := by
  obtain ⟨f,a⟩ := arg
  unfold bindFormal
  dsimp only
  split
  · rename_i word_
    rw [valueSlot,if_pos (Bool.and_eq_true_iff.mp word_).1]
    exact words.bind (fun _ => (append _).bind (fun _=>constant _ 0))
  exact constant ..

theorem bind_home (b : Bindings) (x : String) : Uses (bindLocal b x) 1 := by
  unfold bindLocal
  dsimp only
  split
  · exact words.bind (fun _=>constant _ 0)
  simp only [pure_bind]
  exact (external (kind:="s") (by decide)).bind (fun _=>constant _ 0)

theorem store (slots : Names) (x : String) : Uses (install slots x) 0 := by
  unfold install
  split
  · exact constant ..
  exact save _

theorem fields (root : Bool) (ln : Line) (d : Declaration) (argv : List String) : Uses (arguments ln d argv) (slots d root) := by
  let names := (splitLocals d).1
  let args := d.procedure.get!.frame.formals.zip argv
  have first := folded args valueSlot (bind_value ln) {}
  have capacities := Nat.le_trans (values_le d.procedure.get!.frame.formals argv) (Inlining.byValue d root)
  have next (bindings) : Uses (names.foldlM bindLocal bindings) (Inlining.homes d.body.toList) := by
    have cost := folded names (fun _=>1) bind_home bindings
    rw [Worklist.weight_one] at cost
    exact cost.le (Inlining.locals d)
  have finish (b : Bindings) : Uses (names.forM (install b.slots)) 0 := by
    have c := each names (fun _=>0) (fun x _=>store b.slots x)
    rwa [Inlining.tick_zero] at c
  exact (first.le capacities).bind (fun b=>(next b).bind (fun c=>(finish c).bind (fun _=>constant _ 0)))

private theorem targets (es : List String) (done_ : String) : Uses (destinations es done_) 1 := by
  unfold destinations
  split
  all_goals first | exact constant .. | skip
  · exact (external (kind:="err") (by decide)).bind (fun _=>constant _ 0)
  constructor
  intro _ _ _ result
  contradiction

theorem entering (f : Frame) (ln : Line) (d : Declaration) (args : List String) (root : Bool) :
    Uses (enter f ln d args) (4 + slots d root) := by
  have a := external (kind:="done") (by decide)
  have b := external (kind:="ok") (by decide)
  have c := external (kind:="err") (by decide)
  constructor
  intro s v t hit
  obtain ⟨_,_,init,h⟩ := ran hit
  obtain ⟨⟨_,_⟩,_,dest,h⟩ := ran h
  obtain ⟨_,_,args,h⟩ := ran h
  obtain ⟨_,_,good,h⟩ := ran h
  obtain ⟨_,_,bad,h⟩ := ran h
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
  have x := Span.plus (a.paid init) ((targets _ _).paid dest)
  have y := Span.plus (b.paid good) (c.paid bad)
  exact Span.le ((x.plus ((fields root _ d _).paid args)).plus y) (by omega)

theorem clean (ln : Line) (names : Array String) (first last : String) : Uses (cleanup ln names first last) 0 := by
  have cost : Uses (names.forM (fun n=>pushWords ln ["clear",n])) 0 := by
    rw [Inlining.forM_eq]
    have pay := each names.toList (fun _=>0) (f:=fun n=>pushWords ln ["clear",n]) (fun _ _=>append _)
    rwa [Inlining.tick_zero] at pay
  exact (append _).bind (fun _=>cost.bind (fun _=>append _))

theorem finish (ln : Line) (call : Call) : Uses (retire ln call) 0 := by
  constructor
  intro s v t h
  obtain ⟨_,_,left,h⟩ := ran h
  obtain ⟨_,before,right,h⟩ := ran h
  have both := Span.plus ((clean _ _ _ _).paid left) ((clean _ _ _ _).paid right)
  dsimp only at h
  cases e : call.propagate <;> cases d : call.done_ <;>
    simp only [e,d,Bool.false_eq_true,if_false,if_true] at h
  all_goals obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h; exact both

private theorem mark (line f key) : Uses (prefixLine line f key) 0 := by
  cases key
  · exact constant ..
  exact append _

private theorem copy (ctx f ln ins) : Uses (copyLine ctx f ln ins) 0 := by
  unfold copyLine
  split
  · exact constant ..
  exact append _

def preCost (root : Bool) (result : Option (Declaration × Call)) :=
  result.elim 0 fun (d,_)=>4 + slots d root

theorem prepared (root : Bool) (h : prepare ctx f line s = .ok choice out) :
    SpanOf s out (preCost root choice) := by
  unfold prepare at h
  cases eq : Source.statement line.words with
  | mk tag ins =>
    simp only [eq] at h
    obtain ⟨_,_,lbl,h⟩ := ran h
    have before := (mark _ _ _).paid lbl
    cases e : eligible ctx f ins with
    | none =>
      simp only [e,pure_bind] at h
      obtain ⟨_,_,write,h⟩ := ran h
      obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj h
      exact Span.plus before ((copy _ _ _ _).paid write)
    | some pair =>
      obtain ⟨d,params⟩ := pair
      simp only [e] at h
      obtain ⟨_,_,open_,h⟩ := ran h
      obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj h
      exact Span.le (Span.plus before ((entering f line d params root).paid open_)) (by simp [preCost])

end ViveProofs.Cost.Naming
