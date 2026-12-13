-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.MethodBindings

namespace Vive.Core

def Ty.sliceElement? : Ty → Option Ty
  | .array _ t | .ref (.array _ t) | .buf t | .ref (.buf t) | .compact t | .ref (.compact t) | .slice t => some t
  | _ => none

/-- A parameter carries an inferred integer duty to all its applications. -/
abbrev Ty.admitsInteger (t : Ty) := t.intDomain?.isSome || (t matches .var _)

def Ty.isIntegerSlice : Ty → Bool
  | .slice t => t.admitsInteger
  | _ => false

/-- Native integer equality also requires an unrestricted representation.
    An open parameter carries both requirements to specialization. -/
def Ty.isIntegerView : Ty → Bool
  | .view _ t => t.intDomain?.any (·.unrestricted) || (t matches .var _)
  | _ => false

namespace TypeBindings

abbrev Env := List (String × Ty)
abbrev Conflict := String × Ty × Ty

@[inline] def bindParameter (bindings : Env) (param : String) (ty : Ty) : Except Conflict Env := do
  let some previous := bindings.lookup param | return (param, ty) :: bindings
  unless previous == ty do
    throw (param, previous, ty)
  return bindings

mutual
  /-- Collect parameter evidence from matching constructors in the checked slot types. -/
  def collect (bindings : Env) (formal actual : Ty) : Except Conflict Env := do
    match formal, actual with
    | .var param, ty =>
      bindParameter bindings param ty
    | .named f fs, .named a ts =>
      if f != a || fs.length != ts.length then return bindings
      collectMany bindings fs ts
    | .view u f, .view v a => if !u || v then collect bindings f a else pure bindings
    | .array m f, .array n a | .arrayPrefix m f, .arrayPrefix n a => if m == n then collect bindings f a else pure bindings
    | .view _ f, a@(.named ..) | .view false f, .ref a@(.named ..)
    | .view _ f, .buf a | .view _ f, .array _ a | .view false f, .ref (.array _ a) | .view false f, .slice a
    | .destinations f, .destinations a | .destination f, .destination a
    | .cell f, .cell a | .buf f, .buf a | .slots f, .slots a | .compact f, .compact a
    | .ref f, .ref a => collect bindings f a
    | .slice f, parent =>
      let some a := parent.sliceElement? | return bindings
      collect bindings f a
    | _, _ => return bindings

  /-- Process nominal arguments or override types together, in declaration order. -/
  def collectMany (bindings : Env) (fs ts : List Ty) : Except Conflict Env := do
    match fs,ts with
    | f :: fs, t :: ts => collectMany (← collect bindings f t) fs ts
    | _, _ => return bindings
end

end TypeBindings

open TypeBindings (collect collectMany)

def Check.inferCallBinding (name : String) (bindings : List (String × Ty)) (formal actual : Ty) :
    Result (List (String × Ty)) :=
  (collect bindings formal actual).mapError fun (param, previous, ty) =>
    s!"'{param}' in '{name}' matches both '{previous.spelling}' and '{ty.spelling}'. Use the same type for every occurrence of '{param}'."

/-- The concrete receiver fixes these caller parameters on the selected method edge.
    Check the full type after inference, including constructors which yield no bindings. -/
def Ty.receiverBindings? (source receiver : Ty) : Option (List (String × Ty)) :=
  (collect [] source receiver).toOption.filter fun env => source.subst env == receiver

/-- Could this open type tuple instantiate to an exact override? Repeated parameters
    must agree across the whole tuple, including inside nominal arguments. -/
def ProcedureBindings.mayOverride (b : ProcedureBindings) (types : List Ty) : Bool :=
  b.targets.any fun (exact, _) =>
    let fixed := collectMany [] types exact
    fixed.toOption.any fun bs => TypeBindings.substTuple types bs == exact

/-- A receiver body is determined before specialization only when no exact tuple
    can take precedence over it. -/
def ProcedureBindings.fixedReceiver? (b : ProcedureBindings) (types : List Ty) : Option String := do
  let target ← b.receiverTarget? types
  guard (!b.mayOverride types)
  return target

/-- A receiver refinement applies only after matching the full nominal type. -/
theorem Ty.receiverBindings?_matches {source receiver : Ty} {fixed : List (String × Ty)}
    (hit : source.receiverBindings? receiver = some fixed) : source.subst fixed = receiver := by
  simpa [Ty.receiverBindings?] using (Option.filter_eq_some.mp hit).2

/-- Fixing parameters already determined by a receiver does not change a forwarded
    argument at any concrete call agreeing on those parameters. -/
theorem Ty.subst_fixed_args (arg : Ty) (fixed actual : List (String × Ty))
    (agree : ∀ name value, fixed.lookup name = some value →
      value.subst actual = (Ty.var name).subst actual) :
    (arg.subst fixed).subst actual = arg.subst actual := by
  induction arg using Ty.rec
    (motive_2 := fun args => (args.map (·.subst fixed)).map (·.subst actual) =
      args.map (·.subst actual))
  case var name =>
    cases hit : fixed.lookup name with
    | none => simp [Ty.subst, hit]
    | some value => simpa [Ty.subst, hit] using agree name value hit
  all_goals simp_all [Ty.subst]

end Vive.Core
