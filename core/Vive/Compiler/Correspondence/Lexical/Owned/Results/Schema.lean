-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Words

/-!
# Reading the declared shape of a returned value

A copyable payload uses its declared word layout. A stored record
contains its fields in physical declaration order. A stored sum
selects the carrier ordinal of the named Surface alternative
and contains precisely its active fields. A designated resource
holds the value of its own nominal type under the supplied
interpretation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

structure Schema where
  width : Nat
  render : (Nat → Place) → Nat → Format Place

namespace Schema

def accepts (value : Schema) (owner : Nominal) (s : Slots) (at_ : Nat → Place) (base : Nat) :=
  (value.render at_ base).holds owner (Place.read s)

def copy (s : Lexical.Shape) : Schema := ⟨s.width,fun at_ base => words at_ base s⟩
def owner (ty : Surface.Ty) : Schema := ⟨1,fun at_ i => Format.only (at_ i) (.nominal ty)⟩
def unit : Schema := ⟨0,fun _ _ => [[]]⟩

def together (x y : Schema) : Schema :=
  ⟨x.width+y.width,fun at_ i => (x.render at_ i).both (y.render at_ (i+x.width))⟩

def fields (xs : List Schema) := xs.foldr together unit

def stored (x : Schema) : Schema :=
  ⟨1,fun at_ i => (Format.only (at_ i) (.packed x.width)).both (x.render (.field (at_ i)) 0)⟩

def arm (id : UInt64) (value : Schema) := stored ((copy (.atom (.fixed id))).together value)

def variants (choices : List (UInt64 × Schema)) : Schema :=
  ⟨1,fun at_ i => choices.flatMap fun (tag,body) => (arm tag body).render at_ i⟩

theorem copied (shape : Lexical.Shape) : (copy shape).accepts θ slots at_ i ↔
    ∃ ws, readAt at_ slots i shape.width = ws.map wrapped ∧ shape.contains ws := words_iff shape

theorem owned (ty : Surface.Ty) : (owner ty).accepts θ slots at_ i ↔
    ∃ v, (at_ i).read slots = some v ∧ θ ty v := Format.only_iff _ _

theorem combined (x y : Schema) : (x.together y).accepts θ s at_ i ↔
    x.accepts θ s at_ i ∧ y.accepts θ s at_ (i+x.width) := Format.both_iff _ _

theorem packed (x : Schema) : x.stored.accepts θ s at_ i ↔
    (∃ fields, (at_ i).read s = some (Value.record fields) ∧ fields.length = x.width) ∧
      x.accepts θ s (.field (at_ i)) 0 := by
  simp only [accepts,stored,Format.both_iff,Format.only_iff,Kind.holds]

theorem choice (xs : List (UInt64 × Schema)) : (variants xs).accepts θ s at_ i ↔
    ∃ tag body, (tag,body) ∈ xs ∧ (arm tag body).accepts θ s at_ i := by
  constructor
  · rintro ⟨r,member,h⟩
    obtain ⟨⟨tag,body⟩,in_,mem⟩ := List.mem_flatMap.mp member
    exact ⟨tag,body,in_,r,mem,h⟩
  · rintro ⟨tag,body,inside,r,mem,h⟩
    exact ⟨r,List.mem_flatMap.mpr ⟨(tag,body),inside,mem⟩,h⟩

private def resolve (types : Surface.TypeEnv) (records : List Core.Record) (fuel : Nat) (ty : Surface.Ty) : Core.Result Schema := do
  if types.isResource ty then return owner ty
  if !Marked.physical types ty then
    match ty with
    | .host _ | .hostSlice _ | .view _ | .text => return owner ty
    | .rawWord => return copy (.atom .word)
    | _ => return copy (← Lexical.Shape.read types ty)
  match fuel with
  | 0 => throw "recursive stored type"
  | fuel+1 =>
    let children (ts : List Surface.Ty) := fields <$> ts.mapM (resolve types records fuel)
    if types.isRecord ty then
      return stored (← children ((types.fields ty).toList.map Prod.snd))
    let cases := types.alternatives ty
    if cases.isEmpty then throw s!"missing cases of {ty.spelling}"
    let branches ← cases.toList.mapM fun (name,ts) => do
      let i ← Marked.ordinal types records ty name
      return (i.toUInt64,←children ts.toList)
    return variants branches

private def depth : Surface.Ty → Nat
  | .result l r => (max (depth l) (depth r)) + 1
  | _ => 1

def read (types : Surface.TypeEnv) (records : List Core.Record) (ty : Surface.Ty) :=
  let fallback := fun () => resolve types records (types.records.size + types.sums.size + depth ty) ty
  if Marked.physical types ty || types.isResource ty then fallback () else
    match Lexical.Shape.read types ty with
    | .ok shape => .ok (copy shape)
    | .error _ => fallback ()

theorem read_copy (free : Marked.physical types ty = false) (ordinary : types.isResource ty = false)
    (known_ : Lexical.Shape.read types ty = .ok shape) : read types records ty = .ok (copy shape) := by
  simp [read,ordinary,free,known_]

end Schema

end Vive.Compiler.Correspondence.Lexical.Owned.Results
