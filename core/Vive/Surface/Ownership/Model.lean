-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Shape

namespace Vive.Surface.Ownership

def pendingTrapMessage := "a modeled trap cannot abandon a pending duty; consume it before this operation"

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

/-- Borrowed inputs keep their declared access. Only an owned binding
    can carry a failure policy. A produced operand belongs to one call. -/
inductive Custody where
  | borrowed (mode : ParamMode)
  | owned (policy : Option FailurePolicy)
  | temporary (id : OperandId)
  deriving Inhabited, Repr, BEq

structure Duty where
  source : Token
  ty : Ty
  custody : Custody
  deriving Inhabited, Repr

def Duty.identity (d : Duty) : DutyId :=
  match d.custody with
  | .temporary id => .inr id
  | _ => .inl d.source.toSite.key

def Duty.retained (d : Duty) := d.custody matches .borrowed _

def Duty.policy (d : Duty) : Option FailurePolicy :=
  match d.custody with
  | .owned policy => policy
  | _ => none

instance : BEq Duty where
  beq a b := a.identity == b.identity && a.ty == b.ty && a.custody == b.custody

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

end Vive.Surface.Ownership
