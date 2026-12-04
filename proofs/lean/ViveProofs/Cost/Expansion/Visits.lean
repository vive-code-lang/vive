-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Source

/-! Bound all recursive work performed by the actual discovery history, including prefixes ending in a rejection. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export (Input Graph choose)
open Inlining (plan physical localDecl linesAt descendants)
open Surface.CallPlan (Mode)

abbrev Pool (g : Graph) := g.decls.keys

theorem within (p : Export.Prepared i g) (path : Execution i g m named tally hist) (f : String→Nat) :
    weight f (Inlining.order hist) ≤ weight f (Pool g) := by
  apply Worklist.within path.once
  intro n h _
  have reached := (Inlining.attempts path.outer).2.1 n h
  exact Std.HashMap.mem_keys.mpr (reached.local_ (Inlining.installed p))

def per (i : Input) (g : Graph) (m : Mode) (f : String→Nat) (n : String) := visits (plan i g m) f (localDecl g n)
def extras (i : Input) (g : Graph) (m : Mode) (f : String→Nat) := weight (per i g m f) (Pool g)
def sites (i : Input) (g : Graph) (m : Mode) := extras i g m (fun _=>1)
def rows (g : Graph) := weight (linesAt g) (Pool g)

theorem extra_le {f h : String→Nat} (each : ∀ n ∈ (plan i g m).selected, f n ≤ h n) :
    extras i g m f ≤ extras i g m h := by
  apply Inlining.smaller
  intro n _
  apply Inlining.smaller
  intro x _
  unfold descendants
  split
  · exact each _ (Std.HashSet.mem_iff_contains.mpr (by assumption))
  exact Nat.le_refl _

theorem constant (k : Nat) (i : Input) (g : Graph) (m : Mode) :
    extras i g m (fun _=>k) = k * sites i g m := by
  have mul (n) : per i g m (fun _=>k) n = k * per i g m (fun _=>1) n := by
    unfold per visits
    rw [←Inlining.times]
    have eq : descendants (plan i g m) (fun _=>k) = (fun n=> k * descendants (plan i g m) (fun _=>1) n) := by
      funext n; unfold descendants; split <;> simp
    rw [eq]
  unfold sites extras
  rw [←Inlining.times,funext mul]

def total (table : Meter) (history : History) (field : Work → Nat) :=
  weight (fun n=>field (table n)) (Inlining.order history)

structure Totals (table : Meter) (history : History) (frames source examined : Nat) : Prop where
  frames : total table history Work.frames ≤ frames
  inputs : total table history Work.inputs ≤ source
  prepared : total table history Work.prepared ≤ source
  screened : total table history Work.screened ≤ examined

theorem Totals.le (t : Totals table history a b c) (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    Totals table history x y z :=
  ⟨Nat.le_trans t.frames ha,Nat.le_trans t.inputs hb,Nat.le_trans t.prepared hb,Nat.le_trans t.screened hc⟩

/-- Sum over the actual attempt history. This also covers an emitted
    reference to a declaration outside the original physical graph. -/
theorem tally (p : Export.Prepared i g) (trace : Execution i g m named meter hist) (valid : Inlining.Intervals (plan i g m))
    (prices : Prices (plan i g m) (physical g) fs ls) :
    Totals meter hist (g.decls.size + extras i g m fs) (rows g + extras i g m ls) (extras i g m ls) := by
  let pool := Pool g
  let f := per i g m fs
  let l := per i g m ls
  have each (n) : Paid (meter n) (localDecl g n) (1+f n) (linesAt g n+l n) := by
    obtain ⟨w,run,ok⟩ := (prices.any valid ((plan i g m).declarations.get! n)).frame i.entry named
    rw [((trace.nested n).unique run).1]
    exact ok
  have count : total meter hist Work.frames ≤ weight (fun n=>1+f n) pool :=
    Nat.le_trans (within p trace _) (Inlining.smaller (fun n _=>(each n).count))
  have size : total meter hist Work.inputs ≤ weight (fun n=>linesAt g n+l n) pool :=
    Nat.le_trans (within p trace _) (Inlining.smaller (fun n _=>(each n).size))
  have queried : total meter hist Work.prepared ≤ total meter hist Work.inputs :=
    Inlining.smaller (fun n _=>(each n).queries)
  have look : total meter hist Work.screened ≤ weight l pool := by
    refine Nat.le_trans (within p trace _) (Inlining.smaller (fun n _=>?_))
    have cap := (each n).screened
    change (meter n).screened + linesAt g n ≤ linesAt g n + l n at cap
    change (meter n).screened ≤ l n
    omega
  rw [Inlining.plus] at size
  rw [Inlining.overhead,Nat.one_mul,show pool.length = g.decls.size from Std.HashMap.length_keys] at count
  exact ⟨count,size,Nat.le_trans queried size,look⟩

def Catalogue (i : Input) (g : Graph) (m : Mode) (table : Meter) (hist : History) :=
  if (choose g i.entry m).selected == .inline then
    let extra := 8192 * sites i g m
    Totals table hist (g.decls.size + 128*sites i g m) (rows g + extra) extra
  else
    let extra := extras i g m (linesAt g)
    Totals table hist (g.decls.size + sites i g m) (rows g + extra) extra

theorem catalogue (trace : Execution i g m named meter hist) (prep : Export.Prepared i g)
    (idx : Export.Indexed i.frameIndex) (valid : Inlining.Intervals (plan i g m)) :
    Catalogue i g m meter hist := by
  by_cases ok : (choose g i.entry m).selected = .inline
  · obtain ⟨f,l,prices,cost⟩ := limited prep idx ok
    have t := tally prep trace valid prices
    have a := extra_le (f:=f) (h:=fun _=>128) (fun _ (s : _ ∈ (plan i g m).selected)=>(cost _ (Inlining.candidate prep s)).1)
    have b := extra_le (f:=l) (h:=fun _=>8192) (fun _ (s : _ ∈ (plan i g m).selected)=>(cost _ (Inlining.candidate prep s)).2)
    rw [constant] at a b
    unfold Catalogue; rw [ok]
    exact t.le (Nat.add_le_add_left a _) (Nat.add_le_add_left b _) b
  have shared : (choose g i.entry m).selected = .shared := by
    cases e : choose g i.entry m <;> simp [e,Surface.Export.Reason.selected] at ok ⊢
  have leaves := Inlining.folding_leaves prep shared
  have t := tally prep trace valid (layer prep idx leaves)
  have charged (f : String→Nat) : extras i g m (layered i g m f) ≤ extras i g m f := by
    refine extra_le (fun y mem=>?_)
    simp [layered,Inlining.terminal prep idx leaves mem]
  unfold Catalogue; rw [shared]
  exact t.le (Nat.add_le_add_left (charged (fun _=>1)) _) (Nat.add_le_add_left (charged (linesAt g)) _) (charged (linesAt g))

theorem source_cost (built : Surface.Program.exportInputs src entries dir = .ok i)
    (graph : Surface.Export.buildGraph i = .ok g) (mode : Mode) (named : Bool) :
    ∃ meter history, Execution i g mode named meter history ∧ Catalogue i g mode meter history :=
  let ⟨t,h,run⟩ := source_run built graph mode named
  ⟨t,h,run,catalogue run ((Export.prepares ..).mp graph) (Inlining.inputs built).indexed (Inlining.inputs built).ranges⟩

end ViveProofs.Cost.Expansion
