-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Symbol.Shape

/-! Equality of native labels recovers every type constructor and
    operand, including types supplied directly to the Core API. -/
namespace ViveProofs.Packages.Symbol.Encoding
open Vive.Core.Naming
open Vive.Core Vive.Compiler.Package CoreSyntax.Types.Rendering

private theorem children (t : Ty) (nested : ∀ u ∈ (shape t).children, Token (typeLabel u))
    (m : x ∈ parts t) : Token x := by
  rcases List.mem_append.mp m with a|b
  · obtain ⟨u,hit,rfl⟩ := List.mem_map.mp a
    exact nested u hit
  exact parameters t b

private theorem token (t : Ty) : Token (typeLabel t) := by
  rw [formula]
  obtain ⟨a,b⟩ := (recognized t).atom
  exact .applied (.literal a b) (fun _ k => children t (fun u _ => token u) k)
termination_by weight t
decreasing_by exact smaller ‹_›

private theorem delimited (t : Ty) : '<' ∉ (shape t).tag.label.toList :=
  fun mem => ((recognized t).atom.2 _ mem).2.2.1 rfl

theorem apart (t : Ty) : ¬Provider (typeLabel t) := by
  rintro ⟨rest,eq⟩
  have take_ := congrArg (List.takeWhile (· != '<')) eq
  have keep : ∀ c ∈ workerPrefix.toList, c != '<' := by decide
  rw [List.takeWhile_append_of_pos keep,formula,headName (delimited t)] at take_
  exact (recognized t).separate ⟨_,take_⟩

private theorem split_label (same : typeLabel t = typeLabel u) :
    (shape t).tag = (shape u).tag ∧ (shape t).children.map typeLabel = (shape u).children.map typeLabel ∧
    (shape t).parameters = (shape u).parameters := by
  rw [formula,formula] at same
  have packed (x : Ty) : ∀ z ∈ parts x, Token z := fun _ k => children x (fun y _ => token y) k
  obtain ⟨name_,args⟩ := applied_inj (delimited t) (delimited u) (packed t) (packed u) same
  have tag := (recognized t).unique (recognized u) name_
  unfold parts at args
  have total := congrArg List.length args
  have fixed := lengths tag (by simpa using total)
  simp only [List.length_append,fixed] at total
  exact ⟨tag,List.append_inj args (Nat.add_right_cancel total)⟩

private theorem recover {xs ys : List Ty} (eq : xs.map typeLabel = ys.map typeLabel)
    (read : ∀ t ∈ xs, ∀ u, typeLabel t = typeLabel u → t = u) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons t ts ih =>
    cases ys with
    | nil => cases eq
    | cons u us =>
      obtain ⟨top,rest⟩ := List.cons.inj eq
      rw [read t List.mem_cons_self _ top,ih rest (fun z m => read z (List.mem_cons_of_mem _ m))]

theorem typeLabel_inj {t u : Ty} (same : typeLabel t = typeLabel u) : t = u := by
  obtain ⟨tag,args,nums⟩ := split_label same
  have cs := recover args fun _ _ _ h => typeLabel_inj h
  exact shape_unique (by cases a : shape t; cases b : shape u; simp_all)
termination_by weight t
decreasing_by exact smaller ‹_›

end ViveProofs.Packages.Symbol.Encoding
