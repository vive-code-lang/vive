-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Product
import Vive.Core.Optimize.ResultTables.Check

/-! Match a packed result lookup in the parsed function. Replay the
    original route to a live C label with the same next block. -/
namespace Vive.Core.Native.ScalarC.Results
open Vive.C.Scalar ResultTables
open Workers (binding outside wordBinary)

def row := Expr.load (.temp 0)
def literal (n : UInt64) := Expr.literal .u64 n.toNat
def offset (x : Expr) (base : UInt64) :=
  if base == 0 then x else Expr.binary .sub x (literal base)

def position (x : Expr) (p : Plan) :=
  let i := offset x p.base
  if p.total then Expr.wordExtreme false i (literal (UInt64.ofNat p.last)) else i

def code (f : ResultTables.Field) :=
  let bits := if f.shift == 0 then row else wordBinary .shr row (literal (UInt64.ofNat f.shift))
  if f.mask == UInt64.ofNat (2^64-1) then bits else Expr.binary .band bits (literal f.mask)

def writes (w : Worker) : List ResultTables.Field → Option (List Action)
  | [] => some []
  | f::more => do
    let dst ← binding w f.slot
    guard (dst.ty = .u64)
    return .assign (.outer dst.place) (code f) :: (← writes w more)

def adjust (bias : Bool) (body : List Action) :=
  if bias then Action.assign (.temp 0) (.binary .sub row (literal 1)) :: body else body

def payload (p : Plan) (body : List Action) :=
  let writes := adjust p.bias body
  if p.holes then Action.branch (.binary .eq row (literal 0)) (C.label p.miss) :: writes else writes

def bounded (p : Plan) (body : List Action) :=
  if p.total then body else Action.branch (outside row p.data.words.size) (C.label p.miss) :: body

def fragment (p : Plan) (src : Variable) (body : List Action) (stored : Bool) : Fragment :=
  let load := Action.assign (.temp 0) (Workers.entry p.data row stored)
  ⟨[.u64],.assign (.temp 0) (position (.load (.outer src.place)) p) ::
    bounded p (load :: payload p body),C.label p.hit⟩

abbrev Sized (p : Plan) := 0 < p.data.words.size ∧ p.data.words.size < 2^64

/-- The selected destination is a checked label. Several source returns
    can finish at the same C return when they publish the same exit. -/
inductive Arrives (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc dest : Nat) : Prop where
  | block (seen : pc ∈ pcs) (same : w.fetch (C.label dest) = w.fetch (C.label pc))
  | ret (seen : dest ∈ pcs) (site : q.code[pc]? = some (.ret ok))
      (last : q.code[dest]? = some (.ret ok)) (done : w.fetch (C.label dest) = some (.ret ok))

def arrive? (q : CheckedProc) (w : Worker) (pcs : List Nat) : Find (Arrives q w pcs) := fun pc dest => do
  if h : pc ∈ pcs ∧ w.fetch (C.label dest) = w.fetch (C.label pc) then return ⟨.block h.1 h.2⟩
  let stop ← stop? q pc dest
  match last : q.code[dest]? with
  | some (.ret ok) =>
    if h : dest ∈ pcs ∧ w.fetch (C.label dest) = some (.ret ok) then
      have site : q.code[pc]? = some (.ret ok) := by
        cases stop.down with
        | same => exact last
        | ret a b => exact a.trans (b.symm.trans last)
      return ⟨.ret h.1 site last h.2⟩
    else none
  | _ => none

inductive Point (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) : Block → Prop where
  | lookup (exact : Claim q pc p (Arrives q w pcs)) (size : Sized p)
      (input : binding w p.slot = some src) (word : src.ty = .u64)
      (outputs : writes w p.fields = some body) : Point q w pcs pc (.transfer (fragment p src body stored))

def check (plans : Index q) (w : Worker) (pcs : List Nat) (pc : Nat) (b : Block) :
    Option (PLift (Point q w pcs pc b)) := do
  let picked ← plans.get? pc
  let p := picked.table
  match src : binding w p.slot, dst : writes w p.fields with
  | some key, some body =>
    if h : Sized p ∧ key.ty = .u64 ∧ ∃ stored, .transfer (fragment p key body stored) = b then
      let claimed ← inspect? q (arrive? q w pcs) pc p
      return ⟨by
        obtain ⟨size,word,_,rfl⟩ := h
        exact Point.lookup claimed.down size src word dst⟩
    else none
  | _,_ => none

abbrev rule (size : Nat) : Group.Extra p texts := fun _ f pc i b =>
  Product.Point f.proc f.worker f.pcs i b ∨ (f.proc.code.size ≤ size ∧ Point f.proc f.worker f.pcs pc b)

abbrev Image (size : Nat) (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes) :=
  Group.Image p name symbol u notes (rule size)

def inspect (size : Nat) (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes) :
    Result (Image size p name symbol u notes) :=
  Group.inspectUnitWith p name symbol u notes fun _ f pc i b => do
    if let some pair := Product.check f.proc f.worker f.pcs i b then return some ⟨.inl pair.down⟩
    if h : f.proc.code.size ≤ size then
      return (check f.resultTables.get f.worker f.pcs pc b).map fun found => ⟨.inr ⟨h,found.down⟩⟩
    else return none

end Vive.Core.Native.ScalarC.Results
