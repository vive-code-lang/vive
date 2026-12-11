-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Layout
import Vive.Compiler.Package.WordContract

/-! Numeric word contracts for a Surface package boundary. Each active
    constructor contributes its payload constraints and canonical padding.
    A new guard is appended when descending through a tag. -/
namespace Vive.Surface.Package

open Vive.Compiler.Package (WordContract)

namespace WordRanges

abbrev Guards := List (Nat × Nat)
abbrev Rows := Array WordContract

def limits (env : TypeEnv) (ty : Ty) : Option (Int × Int) :=
  if ty == .named "Bool" then some (0,1) else (env.domain ty).map (fun n => (n.lower,n.upper))

def interval (lo hi : Int) (edge : String) (offset : Nat) (guards : Guards) : WordContract :=
  ⟨edge,offset,(lo % (2^64)).toNat,(hi % (2^64)).toNat,lo < 0 && 0 ≤ hi,guards⟩

def bound (lo hi : Int) (edge : String) (offset : Nat) (guards : Guards) (out : Rows) : Rows :=
  if lo == 0 && hi == 2^64-1 then out else out.push (interval lo hi edge offset guards)

def zero (edge : String) (offset : Nat) (guards : Guards) : WordContract :=
  ⟨edge,offset,0,0,false,guards⟩

def pad (from_ to_ : Nat) (edge : String) (offset : Nat) (guards : Guards) (out : Rows) : Rows := Id.run do
  let mut out := out
  for lane in [from_:to_] do
    out := out.push (zero edge (offset+1+lane) guards)
  return out

def append (env : TypeEnv) (edge : String) (ty : Ty) (offset : Nat) (guards : Guards) (out : Rows) :
    Option Rows := do
  if (Ownership.coreType? env ty).isSome then return out
  if let some (lo,hi) := limits env ty then return bound lo hi edge offset guards out
  let fields := fun (fs : Array Layout.Field) active start =>
    fs.foldlM (fun acc f => append env edge f.type (offset+f.offset) active acc) start
  if env.isRecord ty then
    fields (Layout.recordFields env ty) guards out
  else if env.isOutcome ty then
    let arms := Layout.arms env ty
    let start := bound 0 (Int.ofNat (arms.size-1)) edge offset guards out
    let width := arms.foldl (fun n a => max n a.width) 0
    arms.foldlM (fun acc a => do
      let active := guards ++ [(offset,a.ordinal)]
      let acc ← fields a.fields active acc
      return pad a.width width edge offset active acc) start
  else return out
partial_fixpoint

end WordRanges

def ranges (env : TypeEnv) (ty : Ty) (offset : Nat) (edge : String) (guards : WordRanges.Guards := []) :
    Array WordContract :=
  (WordRanges.append env edge ty offset guards #[]).getD #[]

end Vive.Surface.Package
