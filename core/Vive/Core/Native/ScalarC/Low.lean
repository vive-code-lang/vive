-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Image
import Vive.Core.Native.ScalarC.Low.Reduced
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

abbrev reduced (w : Worker) := reducedAt (layout w)

inductive Expression (q : CheckedProc) (pc : Nat) (mask : Mask) (w : Worker) (dst : Nat) (f : Formula) (e : Expr) : Prop where
  | original (known : Workers.Rendered q pc (homes mask w) (layout w) f e)
  | reduced (small : narrow mask dst) (rhs : reduced w f = some e)

abbrev Output (mask : Mask) (w : Worker) (i : Nat) := (binding w i).all (·.ty == ty mask i) = true

abbrev Division (plan : StoredWord.Plan proc) (pc : Nat) (mask : Mask) (w : Worker) (pcs : List Nat) (q r : Nat) (x y : Arg) (yes no : Nat) (b : Block) :=
  Word mask w x ∧ Word mask w y ∧ Output mask w q ∧ Output mask w r ∧
    (Workers.Division.check y ≠ .alwaysRefuse → yes ∈ pcs) ∧ (Workers.Division.check y ≠ .known → no ∈ pcs) ∧
    Workers.Division.Matches (Thunk.pure plan) pc (homes mask w) w q r x y yes no b

inductive Rule (q : CheckedProc) (pc : Nat) (mask : Mask) (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | ret : Rule q pc mask w pcs (.ret ok) (.ret ok)
  | jump (next : dst ∈ pcs) : Rule q pc mask w pcs (.jump dst) (Workers.jump dst)
  | write {f : Formula} (uses : Inputs mask w f) (rhs : Expression q pc mask w dst f e)
      (out : binding w dst = some v) (kind : v.ty = ty mask dst) (next : yes ∈ pcs) :
      Rule q pc mask w pcs (.step (f.source dst) yes no) (Workers.assignment v e yes)
  | division {plan : StoredWord.Plan q} (h : Division plan pc mask w pcs i j x y yes no b) :
      Rule q pc mask w pcs (.step (.divmod i j x y) yes no) b
  | compare (left : Word mask w x) (right : Word mask w y)
      (target : Workers.Branch q pc (homes mask w) pcs op x y yes no b) :
      Rule q pc mask w pcs (.step (.cmp op x y) yes no) b

private def wordType (mask : Mask) (vars : Workers.Bindings w) (arg : Arg) : Decidable (Word mask w arg) :=
  match arg with
  | .lit _ => .isTrue trivial
  | .reg i => vars.hasType i (ty mask i)

private abbrev Widened (mask : Mask) (w : Worker) := {h : Homes // h = homes mask w}

private def expression (plan : StoredWord.Plan q) (pc : Nat) (vars : Workers.Bindings w) (wide : Widened mask w)
    (dst : Nat) (f : Formula) (e : Expr) : Option (PLift (Expression q pc mask w dst f e)) :=
  match Workers.checkTarget (Thunk.pure plan) pc wide.val vars.homes f e with
  | some ok => some ⟨.original (by simpa only [wide.property,vars.homes_eq] using ok.down)⟩
  | none =>
    if h : narrow mask dst ∧ reducedAt vars.homes f = some e then
      some ⟨.reduced h.1 (by simpa only [reduced,vars.homes_eq] using h.2)⟩
    else none

private def check (plan : StoredWord.Plan q) (pc : Nat) (vars : Workers.Bindings w) (wide : Widened mask w)
    (pcs : List Nat) [DecidablePred (· ∈ pcs)]
    (i : Instr) (b : Block) : Option (PLift (Rule q pc mask w pcs i b)) :=
  letI := wordType mask vars
  match i with
  | .ret ok => if same : Block.ret ok = b then some ⟨same ▸ Rule.ret⟩ else none
  | .jump j => if h : j ∈ pcs ∧ Workers.jump j = b then some ⟨h.2 ▸ Rule.jump h.1⟩ else none
  | .step (.divmod i j x y) yes no =>
    if h : Division plan pc mask w pcs i j x y yes no b then some ⟨.division h⟩ else none
  | .step (.cmp cmp x y) yes no => do
    if h : Word mask w x ∧ Word mask w y then
      let edge ← Workers.checkBranch (Thunk.pure plan) pc wide.val pcs cmp x y yes no b
      return ⟨.compare h.1 h.2 (wide.property ▸ edge.down)⟩
    none
  | .step op yes no => write op yes no
  | _ => none
where
  write (op : Op) (yes no : Nat) : Option (PLift (Rule q pc mask w pcs (.step op yes no) b)) :=
    letI := wordType mask vars
    do
      let ⟨dst,f,same⟩ ← Workers.writes op
      let rhs ← Workers.assigned b
      let ⟨v,out⟩ ← vars.read dst
      if h : Inputs mask w f ∧ v.ty = ty mask dst ∧ yes ∈ pcs ∧ Workers.assignment v rhs yes = b then
        let e ← expression plan pc vars wide dst f rhs
        return ⟨same ▸ h.2.2.2 ▸ Rule.write h.1 e.down out h.2.1 h.2.2.1⟩
      none

abbrev Point (q : CheckedProc) (mask : Mask) (w : Worker) (pcs : List Nat) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ Rule q pc mask w pcs i b

private def checkPoint (plan : StoredWord.Plan q) (vars : Workers.Bindings w) (wide : Widened mask w)
    (targets : Workers.Targets w pcs) (pc : Nat) :
    Result (PLift (Point q mask w pcs pc)) :=
  letI := targets.present
  match a : q.code[pc]?, targets.blocks.read (C.label pc) with
  | some i,some ⟨body,b⟩ =>
    match check plan pc vars wide pcs i body with
    | some ok => .ok ⟨i,body,a,b,ok.down⟩
    | none => .error s!"PC {pc}: unproved C block over projected words"
  | _,_ => .error s!"PC {pc}: missing C block"

/-- Only a declared uint32_t local can supply a projected word. -/
def mask (q : CheckedProc) (vars : Nat → Option Variable) : Mask :=
  WordDemand.localMask q fun i => (vars i).any (·.ty == .u32)

theorem mask_type (small : narrow (mask q vars) i) (hit : vars i = some v) : v.ty = .u32 := by
  simpa [hit] using (WordDemand.narrow_localMask.mp small).2

structure Certificate (q : CheckedProc) (w : Worker) where
  plan : StoredWord.Plan q
  demand : WordDemand.Certificate q plan
  declared : demand.mask = mask q (binding w)
  signature : Workers.Signature q w
  pcs : List Nat
  entry : w.entry = C.label 0
  first : 0 ∈ pcs
  points : ∀ pc ∈ pcs, Point q demand.mask w pcs pc

def certifyFrame (frame : Workers.Frame q w pcs) : Result {c : Certificate q w // c.pcs = pcs} := do
  let plan := frame.plan.get
  let m := mask q frame.vars.val
  if ok : WordDemand.ValidMask m plan then
    let need : WordDemand.Certificate q plan := ⟨m,⟨_,rfl⟩,ok⟩
    let wide : Widened need.mask w :=
      ⟨{frame.vars.homes with widen := narrow need.mask},by simp only [frame.vars.homes_eq,homes]⟩
    let points ← Certification.all (checkPoint plan frame.vars wide frame.targets) pcs
    have declared : need.mask = mask q (binding w) := congrArg (mask q) frame.vars.property
    return ⟨⟨plan,need,declared,frame.signature,pcs,frame.entry,frame.starts,points.down⟩,rfl⟩
  throw "cannot justify discarded high bits at every read"

def certify (q : CheckedProc) (w : Worker) : Result (Certificate q w) :=
  Workers.readFrame q w fun _ frame => (certifyFrame frame).map Subtype.val

abbrev Image (p : Checked) (name symbol : String) (u : C.TranslationUnit) :=
  ScalarC.Image p name symbol u Certificate

def inspectUnit (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u) :=
  inspectWith certify p name symbol u

end Vive.Core.Native.ScalarC.Low
