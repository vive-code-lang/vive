-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Contract

/-! Check a constructor against constant fields and empty backing stores.
    Calls may pack nested records. Zero capacity leaves memory unchanged. -/
namespace Vive.Core.Reference.Library.Adapter.Initializer

inductive Store where | buffer | slots deriving DecidableEq
abbrev Item := Payload Empty Store

/-- Read the declared zero initializer. A buffer or slot store starts empty. -/
def declared? (p : Checked) (ty : Ty) (w : Int := 0) : Option Item :=
  match ty with
  | .word => some (.word (.lit (intWord w)))
  | .buf _ => some (.atom .buffer)
  | .slots _ => some (.atom .slots)
  | .named name args => do
    let r ← p.findRecord? name
    let overrides ← r.emptyValue?
    let members := if r.cases.isEmpty then r.fieldsAt args else (r.caseFields args 0).map Prod.fst
    let fields ← members.mapM fun f => declared? p f.ty ((overrides.lookup f.name).getD 0)
    return .tuple (if r.cases.isEmpty then fields else .word (.lit 0)::fields)
  | _ => none
partial_fixpoint

def env (x : RunPolicy × Memory) : Env Empty Store where
  scalar e := nomatch e
  object
    | .slots => .indexed 0 #[]
    | .buffer => .buffer 0 #[]
  policy := x.1
  memory _ := x.2

private def primitive (op : Op) (f : Structured Empty Store) (m : Nat) :
    Option (Adapter.Effect (World.structured env) op f m) := match op with
  | .init i (.lit 0) =>
    some ⟨true,f.set! i (.object (.atom .buffer)),m,fun _ => by
      simp only [runOp,readArg,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
  | .sinit i (.lit 0) =>
    some ⟨true,f.set! i (.object (.atom .slots)),m,fun _ => by
      simp only [runOp,readArg,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
  | op => structured? env op f m

def spec (v : Item) (x : RunPolicy × Memory) : Call :=
  ⟨#[none],x.2,x.1,0,true,#[some (v.value (env x))],x.2⟩

def certify? (v : Item) (p : Checked) (q : CheckedProc) :
    Option (Implementation (spec v) p q) := do
  let read : Reader (World.structured env) p := {primitive}
  let c ← read.check q #[.vacant] #[v.symbol] true
  return ⟨c.cost,fun x => by
    have run := c.executes x
    simpa only [spec,Call.runs,World.structured,entry,Env.slots,Array.map_singleton,Payload.render] using run⟩

end Vive.Core.Reference.Library.Adapter.Initializer
