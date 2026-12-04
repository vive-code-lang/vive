-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Formula
import Vive.C.Views.Mapping.Loop

/-! Apply the SSA interval and known-bit transfers to the parsed
    C expressions in a finite kernel. Only the sample word at the
    return is needed to compare the two paths' range checks. -/
namespace Vive.C.Views.Mapping.Facts
open Scalar (Expr Place)
open Core.SSA.WordFacts (Known interval binKnown)

abbrev Frame := List (Nat × Known)

def Input.get (v : Input) (vars : Vars) (s : Frame) : Option Known :=
  match v with
  | .literal x => some (Core.SSA.WordFacts.literal x)
  | .cell var => (word? vars var).bind (s.lookup ·)

def Formula.get (f : Formula) (vars : Vars) (s : Frame) : Option Known := do
  match f with
  | .read x => x.get vars s
  | .binary op x y =>
    let a ← x.get vars s
    let b ← y.get vars s
    guard (op.valid a b)
    return binKnown op.bin a b

def modulo : Scalar.Binary → Bool
  | .add | .sub | .mul | .band | .bor | .xor => true
  | _ => false

/-- The common operand type can constrain the result independently
    of any facts about the variables being converted. -/
def storage : Expr → Known
  | .binary op (.cast .u32 _) (.cast .u32 _) => if modulo op then interval 0 4294967295 else {}
  | _ => {}

def amount (vars : Vars) (s : Frame) (e : Expr) :=
  ((read? e).bind fun x => x.val.get vars s).getD (storage e)

def assign (vars : Vars) (s : Frame) (dst : Place) (e : Expr) : Frame :=
  match word? vars dst with
  | none => []
  | some i => (i,amount vars s e)::s

def estimate (v : Tree) (vars : Vars) (s : Frame) : Known :=
  match v with
  | .ret _ => (s.lookup 0).getD {}
  | .jump next => estimate next vars s
  | .assign p e next => estimate next vars (assign vars s p e)
  | .branch _ l r => (estimate l vars s).join (estimate r vars s)
  | .fixed .. | .guard_ .. | .call .. => {}

def initial (value : Known) (extra : Option Known) : Frame :=
  (0,value) :: extra.elim [] (fun x => [(1,x)])

def captured (p : Plan) : Known :=
  match p.guard_.bound with
  | none => {}
  | some (_,v) => interval 0 v

def inputs (p : Plan) : Frame :=
  initial (interval 0 p.source.maxValue) (p.binding.captured.map fun _ => captured p)

def high (f : Method find w p) :=
  if f.first then (estimate f.kernel.code f.kernel.worker.vars (inputs p)).high else p.source.maxValue

def compatible (f : Method find w p) (r : Route) : Prop :=
  p.binding.maximum = r.limit.bound ∨ fits p.binding.maximum (high f) ∧ fits r.limit.bound (high f)
instance : Decidable (compatible f r) := by unfold compatible; infer_instance

end Vive.C.Views.Mapping.Facts
