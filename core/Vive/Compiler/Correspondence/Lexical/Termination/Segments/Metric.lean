-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Segments.Arithmetic

/-! Infer a rank from comparisons and output terms on a recurrent
    path. A decreasing count may lose a positive half. An increasing
    cursor needs either room below its limit or an exact sequence of
    strides ending at its equality test. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Segments
open Symbolic

inductive Metric where
  | stop
  | smaller (i : Nat)
  | countdown (i : Nat)
  | below (i limit amount : Nat)
  | towards (i : Nat) (goal : UInt64) (amount : Nat)
  deriving DecidableEq

namespace Metric

def valid : Metric → Inputs → Prop
  | .stop | .smaller _ | .countdown _ => fun _ => True
  | .below _ limit amount => fun v => (v limit).toNat + amount ≤ 2^64
  | .towards i goal k => Lands i goal k

def cost : Metric → Inputs → Nat
  | .stop => fun _ => 0
  | .smaller i => fun v => (v i).toNat
  | .countdown i => fun v => if (v i).toNat = 0 then 2^64 else (v i).toNat
  | .below i .. | .towards i .. => fun v => 2^64 - (v i).toNat

def improves (m : Metric) (a b : Inputs) := m.valid a → m.valid b ∧ m.cost b < m.cost a

def begins (m : Metric) (b : Branch) := Relation b (fun _ w => m.valid w)

def begin? (b : Branch) : (m : Metric) → Option (PLift (m.begins b))
  | .stop | .smaller _ | .countdown _ => some ⟨fun _ _ => True.intro⟩
  | .below _ j k =>
    if h : k ≤ 1 then some ⟨fun {v t ys} _ _ => by have := (lane ys j).toNat_lt; change (lane ys j).toNat + k ≤ 2^64; omega⟩
    else
      match hit : returned b j with
      | some expr =>
        if h : (guarded b expr).hi + k ≤ 2^64 then
          some ⟨fun test fit => by
            have := within test expr
            change (lane _ j).toNat + k ≤ 2^64
            rw [word hit fit]; omega⟩
        else none
      | none => none
  | .towards i goal k =>
    match known : returned b i with
    | some (.lit val) =>
      let n := (goal.toNat-val.toNat)/k
      if hit : val.toNat + n*k = goal.toNat then
        some ⟨fun _ fit => ⟨n,by rw [word known fit]; exact hit⟩⟩
      else none
    | _ => none

private def previous (i : Nat) := Term.bin .sub (.input i) (.lit 1)

private theorem countedDown {b : Branch} (again : Test.mk .different (previous i) (.lit 0) ∈ b.1)
    (step : returned b i = some (previous i)) : Relation b (countdown i).improves := by
  intro v tag ys tests fit _
  have eq := word step fit
  have more : ((previous i).eval v).toNat ≠ 0 := tests _ again
  have bound := (v i).toNat_lt
  refine ⟨True.intro,?_⟩
  simp only [cost,eq,more,if_false]
  simp [previous,Term.eval,Core.IR.Bin.eval,UInt64.toNat_sub] at more ⊢
  split <;> omega

private theorem less {b : Branch} (test : Test.mk .less (.lit 1) (.input i) ∈ b.1)
    (shrink_ : returned b i = some (shrink i)) : Relation b (smaller i).improves := by
  intro v t ys path fit _
  have guard : 1 < (v i).toNat := path _ test
  refine ⟨True.intro,?_⟩
  change (lane ys i).toNat < (v i).toNat
  rw [word shrink_ fit]
  exact halves v guard

private theorem room {b : Branch} (test : Test.mk .less (.input i) (.input j) ∈ b.1)
    (cap : returned b j = some (.input j)) (expr : returned b i = some x) (advance : added i x = some k) (nonzero : 0 < k) :
    Relation b (below i j k).improves := by
  intro v tag ys path fit limit
  have before : (v i).toNat < (v j).toNat := path _ test
  change (v j).toNat + k ≤ 2^64 at limit
  have space : (v i).toNat + k < 2^64 := by omega
  have higher := displacement advance space
  change (lane ys j).toNat + k ≤ 2^64 ∧ 2^64 - (lane ys i).toNat < 2^64 - (v i).toNat
  simp only [word cap fit,word expr fit,Term.eval,higher]
  exact ⟨limit,by omega⟩

private theorem fixed {b : Branch} (test : Test.mk .different (.input i) (.lit w) ∈ b.1)
    (expr : returned b i = some x) (advance : added i x = some k) (nonzero : 0 < k) : Relation b (towards i w k).improves := by
  intro v tag ys path fit initial
  have more : (v i).toNat ≠ w.toNat := path _ test
  obtain ⟨valid,greater⟩ := Lands.advance initial advance nonzero more (word expr fit)
  refine ⟨valid,?_⟩
  have := (lane ys i).toNat_lt
  change 2^64 - (lane ys i).toNat < 2^64 - (v i).toNat
  omega

def improve? (b : Branch) : (m : Metric) → Option (PLift (Relation b m.improves))
  | .stop => none
  | .countdown i =>
    if h : Test.mk .different (previous i) (.lit 0) ∈ b.1 ∧ returned b i = some (previous i) then some ⟨countedDown h.1 h.2⟩
    else none
  | .smaller i =>
    if h : Test.mk .less (.lit 1) (.input i) ∈ b.1 ∧ returned b i = some (shrink i) then some ⟨less h.1 h.2⟩
    else none
  | .below i j k =>
    match shape : returned b i with
    | some e =>
      if h : Test.mk .less (.input i) (.input j) ∈ b.1 ∧ returned b j = some (.input j) ∧ added i e = some k ∧ k > 0 then
        some ⟨room h.1 h.2.1 shape h.2.2.1 h.2.2.2⟩
      else none
    | _ => none
  | .towards i goal k =>
    match shape : returned b i with
    | some e =>
      if h : Test.mk .different (.input i) (.lit goal) ∈ b.1 ∧ added i e = some k ∧ k > 0 then
        some ⟨fixed h.1 shape h.2.1 h.2.2⟩
      else none
    | _ => none

def candidates (b : Branch) := b.1.filterMap fun
  | ⟨.less,.lit _,.input i⟩ => some (smaller i)
  | ⟨.less,.input i,.input j⟩ => (returned b i >>= added i).map (below i j)
  | ⟨.different,.bin .sub (.input i) _,.lit _⟩ => some (countdown i)
  | ⟨.different,.input i,.lit g⟩ => (returned b i >>= added i).map (towards i g)
  | _ => none

end Metric

end Segments

end Termination

end Vive.Compiler.Correspondence.Lexical
