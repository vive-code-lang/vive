-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Ranges

/-! The serialized range list follows declaration order. Each
    active arm contributes its constraints and padding in order. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

abbrev Generator := Ty → Nat → Guards → List WordContract

def emitted (e : TypeEnv) (edge : String) : Generator := fun t off gs => (ranges e t off edge gs).toList

/-- A full unsigned domain requires no comparison. -/
def restrict (edge : String) (off : Nat) (gs : Guards) (lo hi : Int) : List WordContract :=
  if lo = 0 ∧ hi = 2^64-1 then [] else [interval lo hi edge off gs]

def fill (edge : String) (off : Nat) (gs : Guards) (size width : Nat) :=
  (List.range' size (width-size)).map fun i => zero edge (off+1+i) gs

def parts (get : Generator) (off : Nat) (gs : Guards) (fields : Array Field) :=
  fields.toList.flatMap fun f => get f.type (off+f.offset) gs

def selected (gs : Guards) (off : Nat) (a : Arm) := gs ++ [(off,a.ordinal)]

def payload (get : Generator) (edge : String) (off width : Nat) (gs : Guards) (a : Arm) :=
  parts get off (selected gs off a) a.fields ++ fill edge off (selected gs off a) a.width width

def span (as : Array Arm) := as.foldl (fun n a => max n a.width) 0

def variants (get : Generator) (edge : String) (off : Nat) (gs : Guards) (as : Array Arm) :=
  restrict edge off gs 0 (Int.ofNat (as.size-1)) ++ as.toList.flatMap (payload get edge off (span as) gs)

/-- The immediate word-level shape after provider carrier selection. -/
inductive Form where
  | external
  | number (lo hi : Int)
  | record (fields : Array Field)
  | tagged (arms : Array Arm)

def form (e : TypeEnv) (ty : Ty) : Form :=
  if (Ownership.coreType? e ty).isSome then .external
  else match limits e ty with
  | some (lo,hi) => .number lo hi
  | none =>
    if e.isRecord ty then .record (recordFields e ty)
    else if e.isOutcome ty then .tagged (arms e ty)
    else .external

/-- A refinement describes one layer of a value, with the full
    enclosing tag sequence guarding each nested constraint. -/
def describe (e : TypeEnv) (edge : String) (get : Generator) : Generator := fun ty offset guards =>
  match form e ty with
  | .external => []
  | .number lo hi => restrict edge offset guards lo hi
  | .record fs => parts get offset guards fs
  | .tagged as => variants get edge offset guards as

end ViveProofs.Surface.Layout.Contracts
