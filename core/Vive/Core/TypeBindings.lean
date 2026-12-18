-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.MethodBindings
import Vive.Core.IR.ProcInstance

namespace Vive.Core

def Ty.sliceElement? : Ty → Option Ty
  | .array _ t | .ref (.array _ t) | .buf t | .ref (.buf t) | .compact t | .ref (.compact t) | .slice t => some t
  | _ => none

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

variable {m : Type → Type} [Monad m]

mutual
  /-- Visit corresponding type arguments in declaration order. -/
  @[specialize] def gather (bind : Env → String → Ty → m Env) (bindings : Env) (formal actual : Ty) : m Env := do
    match formal, actual with
    | .var param, ty =>
      bind bindings param ty
    | .named f fs, .named a ts =>
      if f != a || fs.length != ts.length then return bindings
      gatherMany bind bindings fs ts
    | .view u f, .view v a => if !u || v then gather bind bindings f a else pure bindings
    | .view false f, .bytes | .view _ f, .mutbytes => gather bind bindings f .octet
    | .array m f, .array n a | .arrayPrefix m f, .arrayPrefix n a => if m == n then gather bind bindings f a else pure bindings
    | .view _ f, a@(.named ..) | .view false f, .ref a@(.named ..)
    | .view true f, .buf a | .view true f, .array _ a
    | .destinations f, .destinations a | .destination f, .destination a
    | .cell f, .cell a | .buf f, .buf a | .slots f, .slots a | .compact f, .compact a
    | .ref f, .ref a => gather bind bindings f a
    | .slice f, parent | .view false f, parent =>
      let some a := parent.sliceElement? | return bindings
      gather bind bindings f a
    | _, _ => return bindings

  /-- Process nominal arguments or override types together, in declaration order. -/
  @[specialize] private def gatherMany (bind : Env → String → Ty → m Env) (bindings : Env) (fs ts : List Ty) : m Env := do
    match fs,ts with
    | f :: fs, t :: ts => gatherMany bind (← gather bind bindings f t) fs ts
    | _, _ => return bindings
end

def collect := gather bindParameter

def collectMany := gatherMany bindParameter

end TypeBindings

open TypeBindings (collect collectMany)

def Check.scalarLoanMismatch (expected found : String) :=
  s!"A shared reference must keep its type (expected {expected}, found {found}). To read a value, give the result a scalar type. To lend a copy, convert the value before borrowing it."

def Check.parameterIssue (name : String) (bad : TypeBindings.Conflict) :=
  let (param,previous,ty) := bad
  s!"'{param}' in '{name}' matches both '{previous.spelling}' and '{ty.spelling}'. Use the same type for every occurrence of '{param}'."

def Check.inferCallBinding (name : String) (bindings : TypeBindings.Env) (formal actual : Ty) : Result TypeBindings.Env :=
  (collect bindings formal actual).mapError (Check.parameterIssue name)

/-- The concrete receiver fixes these caller parameters on the selected method edge.
    Check the full type after inference, including constructors which yield no bindings. -/
def Ty.receiverBindings? (source receiver : Ty) : Option (List (String × Ty)) :=
  (collect [] source receiver).toOption.filter fun env => source.subst env == receiver

/-- Match one substitution across the whole tuple, including nominal arguments. -/
@[inline] def TypeBindings.matchesTuple (types exact : List Ty) (accept : Env → Bool := fun _ => true) :=
  (collectMany [] types exact).toOption.any fun bs => accept bs && substTuple types bs == exact

def ProcedureBindings.mayOverride (b : ProcedureBindings) (types : List Ty) : Bool :=
  b.targets.any fun (exact, _) => TypeBindings.matchesTuple types exact

/-- A worker keeps its body unless a matching exact tuple selects another.
    An open application may still need to wait for substitution. -/
@[inline] def ProcInstance.fixedWorker? (w : ProcInstance) (row : Option ProcedureBindings) : Option ProcInstance := do
  let some b := row | return w
  if let some n := b.targets.lookup w.types then return ⟨n,[]⟩
  guard (!b.mayOverride w.types)
  return w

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
