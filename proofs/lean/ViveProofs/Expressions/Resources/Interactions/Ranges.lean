-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Divergence
import ViveProofs.Expressions.History.Tracked

/-! A finite resource derivation consumes a contiguous interval of
    native receipts. This includes every reply in its nested public
    tree, and calls that enter a framed supplier. The derivation
    replays when the provider retains that interval. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Interactions
open Reference Lexical.Owned.Exact
open ViveProofs.Expressions.History (Journal Span Tracked CompleteAt replay cut)
open ViveProofs.Ownership.Divergence (Busy Possible)

abbrev Body := Lexical.Owned.Exact.Program

def supply (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) :=
  replies p.contracts (Lexical.Owned.External g policy (replay o t))

variable {p : Body} {g : Checked} {o : Provider.Oracle σ} {t : Journal σ}

private theorem external (h : Lexical.Owned.External g policy (replay o t) name args m a bit out n b) :
    Span t a.2 b.2 (fun u => Lexical.Owned.External g policy (replay o u) name args m a bit out n b) := by
  cases h with
  | native f leaf r => exact (Span.response r).map (fun _ k => .native f leaf k)
  | worker f loc r => exact (Span.execution r).map (fun _ k => .worker f loc k)

private theorem supplied (h : supply p g policy o t name args m a bit out n b) :
    Span t a.2 b.2 (fun u => supply p g policy o u name args m a bit out n b) := by
  obtain ⟨_,source,shape⟩ := h
  exact (external source).map fun _ ok => ⟨_,ok,shape⟩

private theorem tree {r : Runs p (supply p g policy o t) name args earlier m a bit out n b} (record : Records r detail) :
    Span t a.2 b.2 (fun u => RecordsOf p (supply p g policy o u) name args earlier m a bit out n b detail) := by
  induction record with
  | external none called => exact (supplied called).map (fun _ k => ⟨_,.external none k⟩)
  | done h => exact Span.quiet (fun _ => ⟨_,.done h⟩)
  | call req _ _ left right => exact left.combine right (fun _ x y => RecordsOf.call req x y)
  | release req _ ih => exact ih.map (fun _ k => RecordsOf.release req k)
  | item req eff _ ih => exact ih.map (fun _ k => RecordsOf.item req eff k)
  | text req cmp _ ih => exact ih.map (fun _ k => RecordsOf.text req cmp k)

def index (x : Paths.Focus (σ × Nat)) := x.host.2

abbrev move (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) := Paths.Move p (supply p g policy o t)

theorem transition (h : move p g policy o t a e b) :
    Span t (index a) (index b) (fun u => move p g policy o u a e b) := by
  cases h with
  | enter req retained => exact Span.quiet (fun _ => .enter req retained)
  | release req => exact Span.quiet (fun _ => .release req)
  | item req k => exact Span.quiet (fun _ => .item req k)
  | text req k => exact Span.quiet (fun _ => .text req k)
  | call req child =>
    obtain ⟨_,record⟩ := child
    exact (tree record).map fun _ k => .call req k

theorem traversed (h : Paths.Walk (move p g policy o t) a events b) :
    Span t (index a) (index b) (fun u => Paths.Walk (move p g policy o u) a events b) := by
  induction h with
  | here => exact Span.quiet (fun _ => .here)
  | cons stmt _ ih => exact (transition stmt).combine ih (fun _ a b => .cons a b)

def tick (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) (a b : Paths.Focus (σ × Nat)) :=
  ∃ label, move p g policy o t a label b

theorem clips : History.Clips (tick p g policy o) index := by
  rintro _ _ _ ⟨event,hit⟩
  exact (transition hit).map fun _ k => ⟨event,k⟩

end Interactions

end ViveProofs.Expressions.Resources
