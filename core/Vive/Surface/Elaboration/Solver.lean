-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Problem

/-! Apply conversion hints to undetermined operands and check deferred operations. -/

namespace Vive.Surface.Elaboration

/-- Closed uses check the actual type. Uses of a rigid numeric parameter
    accumulate requirements for all its eventual instantiations. -/
def Constraint.checkType (c : Constraint) (env : TypeEnv) (binder? : Option Ty)
    (needs : NumericRequirements) (ty : Ty) : Except (String × String) NumericRequirements :=
  let symbolic := binder? == some ty
  match c with
  | .numeric .. =>
    if symbolic || (env.domain ty).isSome then .ok needs
    else .error ("S_TYPE", s!"numeric operation requires a numeric domain, found {ty}")
  | .scalar .. =>
    if symbolic || env.isScalar ty then .ok needs
    else .error ("S_TYPE", s!"expected a scalar value, found {ty}")
  | .wrapping .. =>
    if symbolic then .ok needs.wrapping
    else if (env.domain ty).any NumericDomain.allowsWrapping then .ok needs
    else .error ("S_TYPE", "wrapping arithmetic requires a built-in integer or a full unsigned domain")
  | .fullWord .. =>
    if symbolic then .ok needs.fullWord
    else if (env.domain ty).any (fun d => d.lower == 0 && d.upper == Int.ofNat (UInt64.size-1)) then .ok needs
    else .error ("S_TYPE", "packed lane operands require a full unsigned domain")
  | .signed .. =>
    if symbolic then .ok needs.signed
    else if (env.domain ty).any (·.lower < 0) then .ok needs
    else .error ("S_UNSUPPORTED", "unary negation requires a negative-bearing domain")
  | .bindable .. | .assignable .. =>
    if Storable ty then .ok needs
    else .error ("S_VIEW", "an incoming view cannot be stored or rebound")
  | .count .. =>
    if symbolic then .ok needs.zeroBased
    else if (env.domain ty).any (fun d => d.lower == 0 && d.upper <= Int.ofNat (UInt64.size-1)) then .ok needs
    else .error ("S_TYPE", "count iteration requires a zero-based numeric domain")

def checkConstraint (path : String) (c : Constraint) : Solve Unit := fun q =>
  let (site,i) := c.subject
  let (ty,store) := q.store.typeOf i
  let q := {q with path, store}
  match ty with
  | none =>
    let message := if c matches .count .. then "unresolved count domain; add a nominal annotation or context"
      else "unresolved numeric contract; add an annotation"
    atSite site "S_INFERENCE" message q
  | some t =>
    match c.checkType q.env q.binder? q.needs t with
    | .error (code,message) => atSite site code message q
    | .ok needs => .ok () {q with needs}

def checkUses (uses : Array (String × Constraint)) : Solve Unit :=
  uses.foldlM (fun _ (path,c) => checkConstraint path c) ()

namespace Defaults
open Unification

/-- Choose hints only for classes that were undetermined before defaulting.
    Installing a hint during this pass would hide later conflicting hints. -/
def collect (state : Store × List Conversion) (hint : Conversion) : Store × List Conversion :=
  let (ty,store) := state.1.typeOf hint.2.2.1
  (store,if ty.isNone then hint :: state.2 else state.2)

def apply (s : Store) (hint : Conversion) : Except String Store :=
  let (path,site,v,ty) := hint
  match s.solve (.exact v ty) with
  | .ok store => .ok store
  | .error _ => failAt path site "S_INFERENCE" "conflicting operand domains; annotate the value or convert an operand"

def solve (s : Store) (ds : Array Conversion) : Except String Store :=
  let (store,hints) := ds.foldl collect (s,[])
  hints.reverse.foldlM apply store

end Defaults

def solveConstraints : Solve Unit := fun q =>
  match Defaults.solve q.store q.defaults with
  | .error reason => .error reason q
  | .ok store => checkUses q.constraints {q with store}

end Vive.Surface.Elaboration
