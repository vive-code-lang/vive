-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Walk

namespace Vive.Core.Reference.Library.SetInto.Walk
open Adapter
private def transfer (k : Phase) (f : Frame) (m j i a)
    (s : f.object? i=some (.atom .row)) (addr : f.number? a=some (.ref .index)) :
    Option (Adapter.Effect (world k) (.stake i a j) f m) := match k with
  | .found => some ⟨true,(f.set! i (obj .after)).set! j (obj .key),m,fun x => by
    let e := world .found x
    have src : liveAt (e.slots f) i=.ok x.val.row := e.held s
    have idx : readArg (e.slots f) a=.ok (x.val.past+x.val.offset).toUInt64 := e.arg addr
    rw [x.property.2] at idx
    dsimp only;rw [x.val.take x.property.1 src idx,Env.put,Env.put];rfl⟩
  | .hole => some ⟨false,f,m,fun x => by
    let e := world .hole x
    have src : liveAt (e.slots f) i=.ok x.val.row := e.held s
    have idx : readArg (e.slots f) a=.ok (x.val.past+x.val.offset).toUInt64 := e.arg addr
    exact x.val.skip x.property.1 x.property.2 src idx⟩
  | .enter _ => none
private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world k) op f m) :=
  match op with
  | .slen .. => f.indexedLength? (.atom .row) .len fun _ => .direct
  | .stake i a j =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .index)
      then transfer k f m j i a h.1 h.2 else none
  | other => structured? (fun x : Input k => env x.val) other f m
private def reader (p : Checked) (k : Phase) : Reader (world k) p where
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .enter live,.eq,.ref .len,.lit 0 => some ⟨!live,fun x => x.val.exhaustion.trans (congrArg Bool.not x.property.1)⟩
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .index,.lit 1 => some ⟨.ref .next,fun _ =>
        (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

private def checker (p : Checked) (pc : Nat) : Flow.Flexible (scheme pc) p := ⟨phases,covers,reader p,sound pc⟩

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec .next) p q) := do
  if vac : VacantLocals q 4 then
    let pc ← q.code.findSome? fun | .step (.stake ..) _ retry => some retry | _ => none
    let c ← (checker p pc).certify? q
    return c.implementation vac 2 fun x => ⟨entered x,rfl,rfl,rfl,rfl⟩
  none
end Vive.Core.Reference.Library.SetInto.Walk
