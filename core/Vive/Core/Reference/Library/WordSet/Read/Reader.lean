-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Calls
import Vive.Core.Reference.Library.WordSet.Read.Update

/-! Bind the measurements, membership test, destructive lookup
    and finalizer to their selected implementations. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
private def metric (b) : WordDeque.Image.Metrics (env b) .old :=
  ⟨fun x => x.val.t.row,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private def release? (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) := match op with
  | .drop j =>
    if h : f.object? j = some (owner false) ∧ m=0 then
      some ⟨true,f.set! j .vacant,1,fun x => by
        obtain ⟨obj,rfl⟩ := h
        have own : liveAt ((world b x).slots f) j = .ok x.val.t.owner := (world b x).held obj
        dsimp only
        simp only [runOp,own,Env.put,bind,Except.bind,pure,Except.pure,Table.released]; rfl⟩ else none
  | _ => none
private def reader (p : Checked) (b : Bool) : Reader (world b) p where
  worker proc f m := worker p b proc f m <|> take? p b proc f m
  primitive op f m := (metric b).effect? op f m <|> release? b op f m <|> structured? (env b) op f m

def paths (p : Checked) (spec : Request → Call) (pat : Bool → Pattern Mark Part)
    (m : ∀ b x, (pat b).eval (world b x)=spec x.val) : Cases spec Bool Mark Part p :=
  ⟨[true,false],by decide,Request.has,world,pat,m,reader p⟩

def certify? (q : Query) (p : Checked) (proc : CheckedProc) : Option (Implementation (spec q) p proc) :=
  (paths p _ (pattern q) (meaning q)).certify? proc

end Vive.Core.Reference.Library.WordSet.Read
