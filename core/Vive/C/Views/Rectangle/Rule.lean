-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Symbols
import Vive.C.Views.Affine.Route
import Vive.C.Views.Affine.Span

namespace Vive.C.Views.Rectangle
open Scalar (Place Expr)

def same (vars : Vars) (p : Place) (a b : Expr) := a = b ∨ Affine.matchingWidth vars p a b
instance : Decidable (same vars p a b) := by unfold same; infer_instance

def matching (t : Transfer) (port : Port) (vars : Vars) (s : Context) :=
  t.view = port.view ∧ analyze vars s.slots t.index = some (.value port.linear)
instance : Decidable (matching t a vars s) := by unfold matching; infer_instance

inductive Byte (p : Plan) (vars : Vars) (s : Context) (t : Transfer) : Context → Prop where
  | read (op : t.action = .load key) (port : p.input = some a) (fits : matching t a vars s)
      (dst : writable p vars key .sample = some i) : Byte p vars s t (s.set i .sample)
  | store (op : t.action = .store x) (port : p.output = some a) (fits : matching t a vars s)
      (before : s.edit = none) (rhs : analyze vars s.slots x = some val) : Byte p vars s t {s with edit:=some val}

def byte? (p : Plan) (vars : Vars) (s : Context) (t : Transfer) : Option {b // Byte p vars s t b} := do
  match action : t.action with
  | .load key =>
    let ⟨a,input⟩ ← p.input.attach
    let ⟨_,dst⟩ ← (writable p vars key .sample).attach
    if fit : matching t a vars s then return ⟨_,.read action input fit dst⟩
    none
  | .store x =>
    let ⟨a,output⟩ ← p.output.attach
    let ⟨_,rhs⟩ ← (analyze vars s.slots x).attach
    if fit : matching t a vars s ∧ s.edit = none then return ⟨_,.store action output fit.1 fit.2 rhs⟩
    none

def normalize (t u : Transfer) (cond_ : Option Expr) :=
  t.toOperands = u.toOperands ∧ u.success = t.success ∧ cond_ = some (Affine.checkedByte t)
instance : Decidable (normalize t u cond_) := by unfold normalize; infer_instance

inductive Rule (p : Plan) (vars : Vars) (s : Context) (k : String) : Block → Block → Context → Prop where
  | word (dst : writable p vars place x = some i) (rhs : analyze vars s.slots a = some x) (fit : same vars place a b) :
      Rule p vars s k (.assign place a k) (.assign place b k) (s.set i x)
  | bytes (op : Byte p vars s t out) (dest : t.success = k) (matches_ : normalize t u cond_) :
      Rule p vars s k (.byte none t) (.byte cond_ u) out

def rule? (p : Plan) (vars : Vars) (s : Context) (k : String) (raw cold : Block) : Option {b // Rule p vars s k raw cold b} :=
  match raw,cold with
  | .assign x a l,.assign y b j => do
    let ⟨v,rhs⟩ ← (analyze vars s.slots a).attach
    let ⟨i,dst⟩ ← (writable p vars x v).attach
    if h : x=y ∧ l=k ∧ j=k ∧ same vars x a b then
      return ⟨s.set i v,by obtain ⟨rfl,rfl,rfl,cap⟩ := h; exact .word dst rhs cap⟩
    none
  | .byte none t,.byte check u => do
    let op ← byte? p vars s t
    if h : t.success = k ∧ normalize t u check then return ⟨op.val,.bytes op.property h.1 h.2⟩
    none
  | _,_ => none

inductive Span (p : Plan) {find : Program.Resolver} {w : Worker} : Affine.Sequence find w l xs → Context → Context → Prop where
  | done : Span p (.stop l) s s
  | skip (more : Span p path s out) : Span p (.jump hit path) s out
  | keep (cmd : Rule p w.vars s k (a.block k) cold b) (more : Span p path b out) :
      Span p (.row cold k a can hit yes diff path) s out

def span? (p : Plan) (path : Affine.Sequence find w l xs) (s : Context) : Option {u // Span p path s u} :=
  match path with
  | .stop _ => some ⟨s,.done⟩
  | .jump _ trail => do let h ← span? p trail s; return ⟨h.val,.skip h.property⟩
  | .row cold k raw _ _ _ _ trail => do
    let z ← rule? p w.vars s k (raw.block k) cold
    let h ← span? p trail z.val
    return ⟨h.val,.keep z.property h.property⟩
  | .invoke .. => none

end Vive.C.Views.Rectangle
