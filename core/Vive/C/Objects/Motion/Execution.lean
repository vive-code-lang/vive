-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Syntax

namespace Vive.C.Objects.Motion
open Scalar (Place Expr Number)
open Machine (Code Slots Bases Frame)

abbrev Cache := List (Place × UInt64)

def Cache.write (p : Place) (x : UInt64) : Cache → Cache
  | [] => [(p,x)]
  | (q,y)::rest => if p = q then (p,x)::rest else (q,y)::Cache.write p x rest

/-- Private words live within their containing worker activation.
    A nested call saves them in its suspended parent. -/
structure Active where
  body : Body
  cache : Cache

abbrev Active.code (ac : Active) := ac.body.code
abbrev Next := Group.Next Active
abbrev Saved := Group.Saved Active
abbrev Bodies := String → Option Body

def open_ (b : Body) : Active := ⟨b,[]⟩
def dispatch (b : Bodies) (symbol : String) := (b symbol).map open_

def save (ac : Active) (s : Slots) (p : Place) (expr : Expr) : Option Active := do
  let n ← expr.eval (Machine.lookup ac.code.worker.vars s)
  return ⟨ac.body,ac.cache.write p (Core.intWord n.val)⟩

def load (ac : Active) (s : Slots) (dst key : Place) : Option Slots := do
  let x ← ac.cache.lookup key
  Machine.put ac.code.worker.vars s dst x.toNat

/-- Each step executes a physical label. Declarations evaluate the
    actual initializer, and an assignment from a private word uses
    the value held in that activation. -/
def step (resolve : Bodies) (base : Bases) (ac : Active) (f : Frame) (ks : List Saved) : Next :=
  match ac.body.fetch f.label with
  | none => .undefined
  | some (.plain b) => Group.perform Active.code (dispatch resolve) base ac f ks (some b)
  | some (.save key expr next) =>
    ((save ac f.slots key expr).map fun ac' => Group.Next.go ac' ⟨next,f.slots,f.heap⟩ ks).getD .undefined
  | some (.load dst key next) =>
    ((load ac f.slots dst key).map fun s => Group.Next.go ac ⟨next,s,f.heap⟩ ks).getD .undefined

def table (t : Machine.Index u) : Bodies := fun name => (t.resolve name).map ofCode

def start (resolve : Bodies) := Group.begin_ Active.code (dispatch resolve)

def state (u : TranslationUnit) (sym : String) (base : Bases) (fuel : Nat) (s : Slots) (m : Memory) :=
  let resolve := table (Machine.Index.prepare u)
  Group.advance (step resolve base) fuel (start resolve sym s m)

def run (u : TranslationUnit) (sym : String) (base : Bases) (fuel : Nat) (s : Slots) (m : Memory) :=
  (state u sym base fuel s m).visible

end Vive.C.Objects.Motion
