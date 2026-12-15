-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Duties
import Vive.Core.Typing.Environment
import Vive.Core.Parallel.Site

/-! Permission demands from a worker's slots, instructions and parallel captures. -/
namespace Vive.Core.Typing

def declaredUses (g : Env) : List Permit := g.slots.toList.flatMap fun s =>
  (if s.derivedForget.isSome then [(.forget,s.ty)] else []) ++
    (match s.ty with
     | .view _ t => [(.object,t)]
     | .buf t => if g.caller.foreignMode == .transport then [(.mobile,t)] else []
     | _ => [])

/-- A shared reader needs permission for the representation it exposes.
    Destination views move each filled item to their arena. -/
def captureDuty (g : Env) (i : Nat) (formal : Slot) : Option Permit := Id.run do
  let s := g.slot i
  if formal.live && formal.origins.isNone && formal.ty.isView && s.ty.isView then return none
  if let .ref (.destinations elem) := s.ty then return some (.mobile,elem)
  if (i < g.caller.args.length || s.captured) && s.live && s.ty.isView then return none
  if formal.live && formal.origins.isNone then
    match s.ty with
    | .ref t | .slice t => return some (.share,t)
    | _ => pure ()
  return some (.mobile,s.ty)

def captures (g : Env) (q : CheckedProc) (pc : Nat) : List Permit := Id.run do
  let .ok site := Parallel.site q pc | return []
  return [site.left,site.right].flatMap fun arm =>
    let formals := (g.callee arm.name).map (·.args)
    (arm.slots.zip (formals.getD [])).filterMap fun (i,s) => captureDuty g i s

def dutyOf : TypeBound → Duty
  | .key => .key
  | .order => .order
  | .integer => .integer
  | .floating => .floating

def usedBy (g : Env) : Op → List Permit
  | .scalar a (.copy _) | .scalar a (.project ..) | .object (.fill _ a _) => [(.copy,g.ty a)]
  | .call name ts .. =>
    (g.callee name).toList.flatMap fun q =>
      q.bounds.map fun (k,n) => (dutyOf k,(Ty.var n).subst (q.params.zip ts))
  | .clear a => [(.forget,g.ty a)]
  | .drop a => [(.dispose,g.ty a)]
  | .hash _ a | .equal a _ | .compareKeys _ a _ => [(.key,g.ty a)]
  | .hashRef _ a | .relateRefs .equal _ a _ => [(.key,(g.ty a).referent)]
  | .relateRefs .compare _ a _ => [(.order,(g.ty a).referent)]
  | .equalViews _ a _ => match g.ty a with | .slice t => [(.integer,t)] | _ => []
  | .copyWithin a .. | .copyFromSlice a .. | .fillRange a (some _) .. =>
    match g.ty a with | .buf t => [(.copy,t),(.forget,t)] | _ => []
  | .extendWithin a .. | .appendSlice a .. | .fillRange a none .. =>
    match g.ty a with | .buf t => [(.copy,t)] | _ => []
  | _ => []

end Vive.Core.Typing
