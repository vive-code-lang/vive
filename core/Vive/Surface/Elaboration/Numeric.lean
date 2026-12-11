-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types
import Vive.Surface.Syntax.Scope

namespace Vive.Surface

def TypeEnv.bound? (types : TypeEnv) (ty : Option Ty) (key : String) : Option Int := do
  let member ← NumericMember.named? key
  let interval ← types.domain (← ty)
  member.bound? interval.lower interval.upper

/-- Lexical values shadow both the type and its module qualifier.
    A numeric parameter has an identity before specialization supplies its bounds. -/
def TypeEnv.endpoint? (env : TypeEnv) (local_ : String → Bool) (binder? : Option Ty)
    (root : Expr) (selector : Token) : Option Ty := do
  let (name,label) ← endpointHead? root selector
  guard (!local_ name.text)
  let key ← match selector.role with
    | .endpoint key => some key
    | _ => if label.isNone then some name.text else none
  if let some binder := binder? then
    if key == binder.spelling then return binder
  let ty := env.asType key
  guard ((env.domain ty).isSome)
  return ty

/-- Conditions on the chosen domain [lower, upper]. There is no default
    domain. A negative lower bound selects signed 64-bit transport. -/
structure NumericRequirements where
  unsigned : Bool := false
  lowerAtMost : Option Int := none
  upperAtLeast : Option Int := none
  /-- Scalar wrapping needs a built-in integer or a full unsigned word. -/
  fixedWidth? : Option Bool := none
  deriving Inhabited, Repr

namespace NumericRequirements

def minSigned : Int := -(2^63)
def maxUnsigned : Int := 2^64-1

def requireLowerAtMost (r : NumericRequirements) (n : Int) :=
  {r with lowerAtMost := some (min n (r.lowerAtMost.getD maxUnsigned))}

def signed (r : NumericRequirements) := r.requireLowerAtMost (-1)

/-- An operand literal need only fit the carrier. A stored or folded
    constant must also lie inside the declared nominal interval. -/
def carrier (r : NumericRequirements) (n : Int) :=
  if n < 0 then r.signed else if n >= 2^63 then {r with unsigned := true} else r

def containing (r : NumericRequirements) (n : Int) : NumericRequirements :=
  {(r.carrier n).requireLowerAtMost n with upperAtLeast := some (max n (r.upperAtLeast.getD minSigned))}

def zeroBased (r : NumericRequirements) := {r.requireLowerAtMost 0 with unsigned := true}
def fullWord (r : NumericRequirements) := r.zeroBased.containing maxUnsigned

def wrapping (r : NumericRequirements) := {r with fixedWidth? := some true}

def possible (r : NumericRequirements) : Bool :=
  r.lowerAtMost.getD maxUnsigned >= (if r.unsigned then 0 else minSigned) && r.upperAtLeast.getD minSigned <= maxUnsigned

def permitsRep (r : NumericRequirements) (rep : Core.IntRep) : Bool :=
  (!r.unsigned || 0 ≤ rep.lower) &&
    rep.lower ≤ r.lowerAtMost.getD maxUnsigned && r.upperAtLeast.getD minSigned ≤ rep.upper

def integerReps : List Core.IntRep :=
  ([.u8,.u16,.u32,.u64] : List Core.IR.WordWidth).flatMap fun w => [⟨false,w⟩,⟨true,w⟩]

def pinsWord (r : NumericRequirements) : Bool :=
  r.unsigned && r.lowerAtMost.getD maxUnsigned ≤ 0 && maxUnsigned ≤ r.upperAtLeast.getD minSigned

def includesIntervals (old new : NumericRequirements) : Bool :=
  let least := old.upperAtLeast.getD minSigned
  (!new.unsigned || old.unsigned) &&
    old.lowerAtMost.getD maxUnsigned ≤ new.lowerAtMost.getD maxUnsigned &&
    (if old.unsigned then max 0 least else least) ≥ new.upperAtLeast.getD minSigned

/-- A fixed-width promise ranges over eight representations. The full
    nominal word shares the interval and wrapping operations of u64. -/
def implies (old new : NumericRequirements) : Bool :=
  if old.fixedWidth? = some true then
    integerReps.all fun rep => !old.permitsRep rep || new.permitsRep rep
  else if new.fixedWidth? = some true then
    old.pinsWord && new.permitsRep ⟨false,.u64⟩
  else old.includesIntervals new

end NumericRequirements

namespace Elaboration

/-- A validated private numeric header. Its binder never enters ground Ty or
    ordinary monomorphic signatures; each call requests its own closed instance. -/
structure NumericTemplate where
  path : String := ""
  decl : Decl := default
  binder : Token := default
  /-- None names this call's binder; some is an already validated closed scalar. -/
  parameterTypes : Array (Option Ty) := #[]
  /-- None shares the numeric binder; some is the validated fixed Bool result.
      Lexical binder identity takes precedence over the spelling Bool. -/
  resultType : Option Ty := none
  deriving Inhabited

end Elaboration
end Vive.Surface
