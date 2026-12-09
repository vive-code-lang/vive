-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Call
import Vive.Compiler.Correspondence.ResidentEdit.Return
import Vive.Compiler.Correspondence.ResidentEdit.Arguments

/-! Recognize the actual selected resident adapter by checking its
    refusal before dispatch and each ordinary handler continuation. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference

abbrev Available (kind : Kind) (n : Nat) := Case.mk kind n true
abbrev Absent (kind : Kind) (n : Nat) := Case.mk kind n false

abbrev Before (kind : Kind) (n : Nat) (q : CheckedProc) :=
  let b := Absent kind n
  Returned b q (Given.entry q) false b.args 0

abbrev After {kind n} (c : Call (Available kind n) p q) (ok : Bool) :=
  Returned _ q (c.resume ok) ok (Available kind n).result kind.final

def Keeps (q : CheckedProc) (n : Nat) :=
  q.decl.args.length = n+1 ∧ q.decl.args[0]?.any (fun f => q.decl.liveOnExit true f && q.decl.liveOnExit false f) = true

instance : Decidable (Keeps q n) := by unfold Keeps; infer_instance

structure Worker (kind : Kind) (n : Nat) (p : Checked) (q : CheckedProc) where
  miss : Before kind n q
  call : Call (Available kind n) p q
  keeps : Keeps call.handler n
  next : (ok : Bool) → .ret ok ∈ call.handler.code → After call ok

def Call.next? (call : Call (Available k n) p q) (ok : Bool) : Option (After call ok) := do
  let b := Available k n
  let route ← follow b p q q.code.size (call.edge ok) call.output 1
  route.returned? ok b.result k.final

/-- A refusal-free handler can have its continuation redirected to
    success before recognition. Check the exits the handler can return. -/
def Call.continuation? (call : Call (Available k n) p q) (ok : Bool) :
    Option (.ret ok ∈ call.handler.code → After call ok) :=
  if let some route := call.next? ok then some (fun _ => route)
  else if h : call.handler.code.any (fun | .ret b => b == ok | _ => false) then none
  else some (fun exit_ => False.elim (h (Array.any_eq_true'.mpr ⟨_,exit_,by simp⟩)))

def worker? (k : Kind) (n : Nat) (p : Checked) (q : CheckedProc) : Option (Worker k n p q) := do
  let absent := Absent k n
  let route ← enter absent p q
  let miss ← route.returned? false absent.args 0
  let call ← call? (Available k n) p q
  let yes ← call.continuation? true
  let no ← call.continuation? false
  if h : Keeps call.handler n then return ⟨miss,call,h,fun | true => yes | false => no⟩
  none

def candidates (g : Checked) (q : CheckedProc) : List Kind := match (q.decl.args.head?.map (·.ty) : Option Ty) with
  | some (.buf _) => [.buffer,.child]
  | some (.array n _) => [.array n]
  | some (.slots _) => [.sparse]
  | some (.cell _) => [.cell]
  | some (.view true ty) => ((ObjectShape.ofType g.records ty).toOption.map Kind.view).toList
  | _ => []

structure Selected (p : Checked) (q : CheckedProc) where
  kind : Kind
  states : Nat
  header : Header p.records q.decl kind states
  proof : Worker kind states p q

def selected? (p : Checked) (q : CheckedProc) : Option (Selected p q) :=
  (candidates p q).findSome? fun k => do
    let n := q.decl.args.length - k.width
    if h : Header p.records q.decl k n then
      let proof ← worker? k n p q
      return ⟨k,n,h,proof⟩
    none

end Vive.Compiler.Correspondence.ResidentEdit
