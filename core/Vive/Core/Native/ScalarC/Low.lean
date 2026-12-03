-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC
import Vive.Core.WordDemand

/-! Reconstruct a projected worker's storage from its actual local C
    declarations. Demand validation checks whether each read of a
    truncated local needs only its low bits or has a fitting value. -/
namespace Vive.Core.Native.ScalarC.Low
open Vive.C.Scalar
open WordDemand (Mask narrow)
open Workers (binding layout HasType Formula)

def ty (mask : Mask) (i : Nat) : CType := if narrow mask i then .u32 else .u64

def homes (mask : Mask) (w : Worker) : Homes := {layout w with widen := narrow mask}

def Word (mask : Mask) (w : Worker) : Arg → Prop
  | .lit _ => True
  | .reg i => HasType w i (ty mask i)

instance (mask w x) : Decidable (Word mask w x) := by cases x <;> unfold Word <;> infer_instance

abbrev Inputs (mask : Mask) (w : Worker) (f : Formula) := ∀ x ∈ f.args, Word mask w x

/-- Two expressions produced specifically for a narrow destination.
    Low literals can be truncated at compilation time. Modular
    computations can use 32-bit arithmetic on 32-bit operands. -/
def reduced (w : Worker) : Formula → Option Expr
  | .word (.lit n) => some (.literal .u64 n.toUInt32.toNat)
  | .binary op x y => do
    guard (LowWord.modular op)
    return Workers.wordBinary op (Workers.small (← (layout w).arg x)) (Workers.small (← (layout w).arg y))
  | _ => none

inductive Expression (q : CheckedProc) (pc : Nat) (mask : Mask) (w : Worker) (dst : Nat) (f : Formula) (e : Expr) : Prop where
  | original (known : Workers.Rendered q pc (homes mask w) (layout w) f e)
  | reduced (small : narrow mask dst) (rhs : reduced w f = some e)

inductive Rule (q : CheckedProc) (pc : Nat) (mask : Mask) (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | ret : Rule q pc mask w pcs (.ret ok) (.ret ok)
  | jump (next : dst ∈ pcs) : Rule q pc mask w pcs (.jump dst) (Workers.jump dst)
  | write {f : Formula} (uses : Inputs mask w f) (rhs : Expression q pc mask w dst f e)
      (out : binding w dst = some v) (kind : v.ty = ty mask dst) (next : yes ∈ pcs) :
      Rule q pc mask w pcs (.step (f.source dst) yes no) (Workers.assignment v e yes)
  | compare (left : Word mask w x) (right : Word mask w y)
      (target : Workers.Branch q pc (homes mask w) pcs op x y yes no b) :
      Rule q pc mask w pcs (.step (.cmp op x y) yes no) b

private def expression (plan : StoredWord.Plan q) (pc : Nat) (mask : Mask) (w : Worker)
    (dst : Nat) (f : Formula) (e : Expr) : Option (PLift (Expression q pc mask w dst f e)) :=
  match Workers.checkTarget (Thunk.pure plan) pc (homes mask w) (layout w) f e with
  | some ok => some ⟨.original ok.down⟩
  | none =>
    if h : narrow mask dst ∧ reduced w f = some e then some ⟨.reduced h.1 h.2⟩
    else none

private def check (plan : StoredWord.Plan q) (pc : Nat) (mask : Mask) (w : Worker)
    (pcs : List Nat) (i : Instr) (b : Block) : Option (PLift (Rule q pc mask w pcs i b)) :=
  match i with
  | .ret ok => if same : Block.ret ok = b then some ⟨same ▸ Rule.ret⟩ else none
  | .jump j => if h : j ∈ pcs ∧ Workers.jump j = b then some ⟨h.2 ▸ Rule.jump h.1⟩ else none
  | .step (.cmp cmp x y) yes no => do
    if h : Word mask w x ∧ Word mask w y then
      let edge ← Workers.checkBranch (Thunk.pure plan) pc (homes mask w) pcs cmp x y yes no b
      return ⟨.compare h.1 h.2 edge.down⟩
    none
  | .step op yes _ => do
    let ⟨dst,f,same⟩ ← Workers.writes op
    let rhs ← Workers.assigned b
    match out : binding w dst with
    | none => none
    | some v =>
      if h : Inputs mask w f ∧ v.ty = ty mask dst ∧ yes ∈ pcs ∧ Workers.assignment v rhs yes = b then
        let e ← expression plan pc mask w dst f rhs
        return ⟨same ▸ h.2.2.2 ▸ Rule.write h.1 e.down out h.2.1 h.2.2.1⟩
      none
  | _ => none

abbrev Point (q : CheckedProc) (mask : Mask) (w : Worker) (pcs : List Nat) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ Rule q pc mask w pcs i b

private def checkPoint (plan : StoredWord.Plan q) (mask : Mask) (w : Worker) (pcs : List Nat) (pc : Nat) :
    Result (PLift (Point q mask w pcs pc)) :=
  match a : q.code[pc]?, b : w.fetch (C.label pc) with
  | some i,some body =>
    match check plan pc mask w pcs i body with
    | some ok => .ok ⟨i,body,a,b,ok.down⟩
    | none => .error s!"PC {pc}: unproved C block over projected words"
  | _,_ => .error s!"PC {pc}: missing C block"

def wideSlots (q : CheckedProc) (w : Worker) : Mask :=
  q.decl.slots.toArray.mapIdx fun i _ => !(binding w i).any (·.ty == .u32)

structure Certificate (q : CheckedProc) (w : Worker) where
  plan : StoredWord.Plan q
  demand : WordDemand.Certificate q plan
  declared : demand.mask = WordDemand.localMask q (wideSlots q w)
  signature : Workers.Signature q w
  pcs : List Nat
  entry : w.entry = C.label 0
  first : 0 ∈ pcs
  points : ∀ pc ∈ pcs, Point q demand.mask w pcs pc

def certifyAt (q : CheckedProc) (w : Worker) (pcs : List Nat) : Result {c : Certificate q w // c.pcs = pcs} := do
  if h : Workers.Signature q w ∧ w.entry = C.label 0 ∧ 0 ∈ pcs then
    let plan := StoredWord.analyze q true
    let mask := WordDemand.localMask q (wideSlots q w)
    if ok : (List.range q.code.size).all (fun pc => WordDemand.valid mask plan pc q.code[pc]!) then
      let need : WordDemand.Certificate q plan := ⟨mask,⟨_,rfl⟩,ok⟩
      let points ← Workers.each (checkPoint plan need.mask w pcs) pcs
      return ⟨⟨plan,need,rfl,h.1,pcs,h.2.1,h.2.2,points.down⟩,rfl⟩
    throw "cannot justify discarded high bits at every read"
  throw "unsupported C slot layout or entry label"

def certify (q : CheckedProc) (w : Worker) : Result (Certificate q w) :=
  (certifyAt q w (Workers.positions q w)).map Subtype.val

abbrev Image (p : Checked) (name symbol : String) (u : C.TranslationUnit) :=
  ScalarC.Image p name symbol u Certificate

def inspectUnit (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u) :=
  inspectWith certify p name symbol u

end Vive.Core.Native.ScalarC.Low
