-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Model

/-! Lift the checked fill or reverse kernel through its
    actual selected callers. Invalid byte carriers receive a
    separate proof of preflight refusal before any access. -/
namespace Vive.Core.Reference.Library.Bytes.Edit

open Adapter
abbrev Slot := Symbol Bool Unit
abbrev Frame := Template Bool Unit
def source : Slot := .object ()
def byte : Slot := .word (.ref false)
def size : Slot := .word (.ref true)
def slots (q : Query) (v : Slot) := match q with | .fill => #[source,byte,v] | .reverse => #[source,v]
def input (q) := slots q .vacant
def out (q) := slots q size
def env (q : Query) (x : Request) : Env Bool Unit where
  scalar n := if n then x.v.length.toUInt64 else x.b.toUInt64
  object _ := .byteView x.v
  policy := x.policy
  units := units q x.v
  memory n := if n=0 then x.m else final q x
private def call (q : Query) (c : raw q proc) : Summary (env q) p (entry (env q) proc (input q)) 0 :=
  ⟨true,out q,1,price q,false,fun x => by have h := run (p:=p) q c x; cases q <;> exact h,by intro h; contradiction⟩
private def reader [DecidableEq Instr] (p : Checked) (q : Query) : Reader (env q) p where
  worker proc f m := do
    if h : f=input q ∧ m=0 then
      let c ← raw? q proc
      return h.1 ▸ h.2 ▸ call q c.down
    none
  compare op a b := match op,a,b with
    | .le,.ref false,.lit n => if h : n=255 then some ⟨true,fun x => by subst n; exact decide_eq_true (byte_fits x.b)⟩ else none
    | _,_,_ => none

structure Wide where
  v : ByteView
  b : UInt64
  large : ¬b≤255
  policy : RunPolicy
  m : Memory
def wide (w : Wide) : Env Bool Unit where
  scalar _ := w.b
  object _ := .byteView w.v
  memory _ := w.m
  policy := w.policy
private def invalid (p : Checked) : Reader wide p where
  compare op a b := match op,a,b with
    | .le,.ref false,.lit n => if h : n=255 then some ⟨false,fun x => by subst n; exact decide_eq_false x.large⟩ else none
    | _,_,_ => none
abbrev Reject (p : Checked) (proc : CheckedProc) := CheckedReturn wide p proc (input .fill) (input .fill) false true 0 0
def check (p : Checked) (proc : CheckedProc) : Query → Type | .fill => Reject p proc | .reverse => Unit
def check? (p : Checked) (proc : CheckedProc) : (q : Query) → Option (check p proc q)
  | .fill => (invalid p).check proc (input .fill) (input .fill) false true
  | .reverse => some ()

def formals : Query → List (Ty × Bool)
  | .fill => [(.mutbytes,true),(.word,true),(.word,false)]
  | .reverse => [(.mutbytes,true),(.word,false)]
def shape (q : Query) (proc : CheckedProc) := proc.decl.args.map (fun a => (a.ty,a.live))=formals q
instance (q : Query) (proc : CheckedProc) : Decidable (shape q proc) := inferInstanceAs (Decidable (_ = _))

structure Certificate (p : Checked) (proc : CheckedProc) (q : Query) where
  signature : shape q proc
  worker : Implementation (spec q) p proc
  preflight : check p proc q
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) : Option (Certificate p proc q) := do
  if s : shape q proc then
    let h ← (reader p q).check proc (input q) (out q) true (final:=1)
    let no ← check? p proc q
    return ⟨s,⟨h.cost,fun x => by cases q <;> exact h.executes x⟩,no⟩
  none
theorem Certificate.rejects (c : Certificate p proc .fill) (w : Wide) :
    let f := Fill.inputs w.v w.b
    Returns p w.policy (show Reject p proc from c.preflight).cost.fixed (Machine.frame proc f) w.m false f w.m ∧
      Preflight w.policy (Machine.frame proc f) w.m :=
  ⟨c.preflight.executes w,c.preflight.preflight rfl w⟩

end Vive.Core.Reference.Library.Bytes.Edit
