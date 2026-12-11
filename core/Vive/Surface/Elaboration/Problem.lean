-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass
import Vive.Surface.Elaboration.Numeric
import Vive.Surface.Elaboration.Unification

/-! Shared nominal variables, equations, and deferred use constraints. -/

namespace Vive.Surface.Elaboration

structure Local where
  token : Token
  var : Var
  countIndex : Bool := false
  parameter : Bool := false
  observation : Bool := false
  deriving Inhabited

abbrev InputSlot := Token × Var × ParamMode
abbrev FormalParams := Array InputSlot

structure Signature where
  params : FormalParams
  /-- One monomorphic identity shared by the body and all callers. -/
  result : Var
  deriving Inhabited

/-- Retarget only after this occurrence's numeric cell is known. Site alone is
    not identity: separate checked functions/clones can share authored sites. -/
structure TemplateCall where
  template : Token := default
  functionName : String := ""
  path : String := ""
  site : Site := default
  «variable» : Var := 0
  deriving Inhabited

inductive Constraint where
  | numeric (s : Site) (v : Var)
  | scalar (s : Site) (v : Var)
  | wrapping (s : Site) (v : Var)
  | signed (s : Site) (v : Var)
  | assignable (s : Site) (v : Var)
  | bindable (s : Site) (v : Var)
  | count (s : Site) (v : Var)
  | fullWord (s : Site) (v : Var)
  deriving Inhabited

def Constraint.subject : Constraint → Site × Var
  | .numeric s i | .scalar s i | .signed s i | .wrapping s i
  | .count s i | .assignable s i | .bindable s i | .fullWord s i => (s,i)

def Storable : Ty → Prop
  | .named _ | .result .. | .rawWord => True
  | .view _ | .host _ | .hostSlice _ | .text => False

instance : Decidable (Storable t) := by cases t <;> unfold Storable <;> infer_instance

abbrev Conversion := String × Site × Var × Ty

structure Problem where
  env : TypeEnv
  /-- Only set during isolated package scheme admission. No abstract value
      enters an instance, ABI, or lowering. -/
  binder? : Option Ty := none
  needs : NumericRequirements := {}
  externalNames : Std.HashSet String := {}
  path : String := ""
  heads : StatementHeads := {}
  store : Unification.Store := {}
  signatures : Std.HashMap String Signature := {}
  templates : Std.HashMap String NumericTemplate := {}
  templateCalls : Array TemplateCall := #[]
  functionName : String := ""
  tags : Std.HashSet String := {}
  constraints : Array (String × Constraint) := #[]
  defaults : Array Conversion := #[]
  locals : Std.HashMap String Local := {}
  scope : Std.HashSet String := {}
  exprs : SiteMap (Var × Option CallTarget) := {}
  bindings : SiteMap Var := {}
  origins : SiteMap Token := {}
  synthetic : SiteMap Site := {}
  stored : Std.HashSet (Nat × Nat) := {}
  calls : Std.HashSet String := {}
  result : Ty := .named "Bool"
  inside : Nat := 0
  task : Bool := false
  taskDepth : Nat := 0
  pending : Std.HashSet String := {}
  deriving Inhabited

abbrev Solve := Pass Problem

def atSite (s : Site) (code msg : String) : Solve α := do
  liftM <| failAt (← get).path s code msg

def fresh (type : Option Ty := none) : Solve Var := modifyGet fun q =>
  let (i,store) := q.store.fresh type
  (i,{q with store})

def root (v : Var) : Solve Var := modifyGet fun q =>
  let (i,store) := q.store.root v
  (i,{q with store})

def typeOf (v : Var) : Solve (Option Ty) := modifyGet fun q =>
  let (ty,store) := q.store.typeOf v
  (ty,{q with store})

def incompatible (s : Site) (a b : Ty) : Solve α := do
  let env := (← get).env
  let hint := if (env.domain a).isSome && (env.domain b).isSome then "; use an explicit conversion" else ""
  atSite s "S_TYPE" s!"incompatible contracts {a} and {b}{hint}"

def combine (s : Site) (a b : Ty) : Solve Ty := do
  if a != b then incompatible s a b
  return a

def equate (s : Site) (e : Unification.Equation) : Solve Unit := fun q =>
  match q.store.solve e with
  | .ok store => .ok () {q with store}
  | .error c => incompatible s c.left c.right {q with store := c.state}

def specify (s : Site) (v : Var) (ty : Ty) : Solve Unit := equate s (.exact v ty)
def unify (s : Site) (x y : Var) : Solve Unit := equate s (.equal x y)

def known (s : Site) (v : Var) (message : String := "unresolved numeric contract; add an annotation") : Solve Ty := do
  let some ty ← typeOf v | atSite s "S_INFERENCE" message
  return ty

def require (c : Constraint) : Solve Unit := modify fun q => {q with constraints := q.constraints.push (q.path,c)}

end Vive.Surface.Elaboration
