-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Shape

namespace Vive.Surface.Ownership

/-- A scoped failure can keep its primary error or replace it with a terminal's error.
    Explicitly consuming an owner removes its obligation under either policy. -/
inductive FailurePolicy where
  | keep | replace
  deriving Inhabited, Repr, BEq

def FailurePolicy.ofString? : String → Option FailurePolicy
  | "keep" => some .keep
  | "replace" => some .replace
  | _ => none

def FailurePolicy.spelling : FailurePolicy → String
  | .keep => "keep"
  | .replace => "replace"

/-- A call operand is identified within its checked function, independently of
    authored binding names and generated source-site ordinals. -/
abbrev OperandId := (Nat × Nat) × Nat

/-- Materialize a checked owning expression in a taking position.
    The original inner site remains the diagnostic and lowering origin. -/
structure OperandTemp where
  identity : OperandId
  source : Site
  ty : Ty
  producer : Option CallTarget
  deriving Inhabited, Repr

abbrev OperandTemps := SiteMap (Array (Option OperandTemp))

abbrev DutyId := Sum (Nat × Nat) OperandId

structure Duty where
  source : Token
  ty : Ty
  retained : Bool := false
  policy : Option FailurePolicy := none
  operand : Option OperandId := none
  deriving Inhabited, Repr

def Duty.identity (d : Duty) : DutyId :=
  match d.operand with
  | some id => .inr id
  | none => .inl d.source.toSite.key

instance : BEq Duty where
  beq a b := a.identity == b.identity && a.ty == b.ty &&
    a.retained == b.retained && a.policy == b.policy

structure FailureExit where
  -- The innermost terminal runs first. A retained parameter must survive a trap.
  cleanup : Array Duty
  deriving Inhabited, Repr

structure FunctionPlan where
  operands : OperandTemps := {}
  entries : SiteMap (List Duty) := {}
  failures : SiteMap FailureExit := {}
  residents : SiteMap ResidentSite := {}
  residentReturns : SiteMap ResidentReturnSite := {}
  profileViolation : Option Site := none
  deriving Inhabited

/-- Key plans by the same resolved name used for signatures and calls. -/
abbrev Plans := Std.HashMap String FunctionPlan

def sameState (a b : List Duty) := a == b

/-- This rule explicitly distinguishes open obligations from retained inputs. -/
def cleanupOrder (live : List Duty) : Array Duty :=
  (live.filter fun o => !o.retained).toArray

end Vive.Surface.Ownership
