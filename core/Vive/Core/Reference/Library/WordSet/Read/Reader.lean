-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Calls
import Vive.Core.Reference.Library.WordSet.Read.Update

/-! Bind the measurements, membership test, destructive lookup
    and finalizer to their selected implementations. The same
    reader exposes the raw index search used during insertion. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
private def metric (b) : WordDeque.Image.Metrics (env b) .old :=
  ⟨fun x => x.val.t.row,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private def modify? : (b : Bool) → (op : Op) → (f : Frame) → (m : Nat) → Option (Adapter.Effect (world b) op f m)
  | true => edit?
  | false => fun _ _ _ => none
private def release? (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) := match op with
  | .drop j =>
    if h : f.object? j = some (owner false) ∧ m=0 then
      some ⟨true,f.set! j .vacant,1,fun x => by
        obtain ⟨obj,rfl⟩ := h
        have own : liveAt ((world b x).slots f) j = .ok x.val.t.owner := (world b x).held obj
        dsimp only
        simp only [runOp,own,Env.put,bind,Except.bind,pure,Except.pure,Table.released]; rfl⟩ else none
  | _ => none
private theorem dirs_ (c : Nat) : mask c+1=(dirs c).toUInt64 := by simp [mask]
private def reader (p : Checked) (b : Bool) : Reader (world b) p where
  worker := worker p b
  primitive op f m := (metric b).effect? op f m <|> release? b op f m <|> modify? b op f m <|> structured? (env b) op f m
  calculate op a b := match op,a,b with
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun _ => by subst n; exact dirs_ _⟩ else none
    | .add,.ref .idx,.lit n => if h : n=1 then some ⟨.ref .link,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
    | .add,.ref .dirs,.ref .idx => some ⟨.ref .addr,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

private def paths (p : Checked) (spec : Request → Call) (pat : Bool → Pattern Mark Part)
    (m : ∀ b x, (pat b).eval (world b x)=spec x.val) : Cases spec Bool Mark Part p :=
  ⟨[true,false],by decide,Request.has,world,pat,m,reader p⟩
abbrev Search (p : Checked) (proc : CheckedProc) := Implementation rawSpec p proc
def raw? (p : Checked) (proc : CheckedProc) : Option (Search p proc) :=
  (paths p _ rawPattern rawMeaning).certify? proc

def ty := Ty.named "HashSet" [.word]
def formals (shared keyed : Bool) :=
  [(if shared then Ty.ref ty else ty,true)] ++ List.replicate (if keyed then 1 else 0) (.word,true) ++ [(.word,false),(.word,false)]
def Shape (proc : CheckedProc) (shared keyed : Bool) :=
  proc.decl.args.map (fun a => (a.ty,a.live)) = formals shared keyed
instance (p : CheckedProc) (a b : Bool) : Decidable (Shape p a b) := inferInstanceAs (Decidable (_ = _))
abbrev Query.shape (q : Query) (proc : CheckedProc) := Shape proc q.shared q.keyed
structure Certificate (p : Checked) (proc : CheckedProc) (q : Query) where
  shape : q.shape proc
  worker : Implementation q.spec p proc
def certify? (p : Checked) (proc : CheckedProc) (q : Query) : Option (Certificate p proc q) :=
  if h : q.shape proc then ((paths p _ (pattern q) (meaning q)).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.WordSet.Read
