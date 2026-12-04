-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Region

/-! A counted loop installs its index inside the loop’s
    lexical region. The index site and body retain
    their types after the outer scope is restored. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open Blocks (Layer)

def indexed (n : Token) (i : Var) (xs : Array Stmt) : Law :=
  fun σ reg ret out => ∃ p, Script reg ret xs.toList p ∧ out = label n (σ i) ++ p

private theorem in_body (go : Block plan env xs) (ctx : Conversions.Scripts.Entry plan q) (same : q.env = env) (lt : i < q.store.size)
    (ok : Parser.Reads (Blocks.indexBody n xs i) q y z) : Journey plan q z (indexed n i xs) := by
  obtain ⟨_,_,read,more⟩ := (reads_bind ..).mp ok
  obtain ⟨cs,d⟩ := tracks (Blocks.introduce n true false ctx.context.base lt) read
  have k := go (ctx.after (Conversions.erased d)) (d.same.env.trans same) more
  obtain ⟨_,h⟩ := k.motion
  refine ⟨⟨_,(Conversions.erased d).then h⟩,?_⟩
  intro σ m
  obtain ⟨p,g,w⟩ := k.writes σ m
  rw [table_eq d.same.signatures,d.same.result] at g
  exact ⟨_,⟨p,g,rfl⟩,(bind read σ).then w⟩

theorem index (go : Block plan env xs) (ctx : Conversions.Scripts.Entry plan q) (e : q.env = env) (lt : i < q.store.size)
    (ok : Parser.Reads (Blocks.repeatIndex n xs i) q y z) : Journey plan q z (indexed n i xs) := by
  obtain ⟨_,_,read,last⟩ := (reads_bind ..).mp ok
  cases last
  let loop := ctx.push .iteration
  let inner := loop.push .lexical
  refine region .iteration ctx ?_ read
  intro _ _ h
  rw [←Layer.region_nested] at h
  exact region .lexical loop (fun p => in_body go inner e lt p) h

end ViveProofs.Inference.Bodies.Occurrences.Statements
