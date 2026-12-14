-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Fields

/-! Read the physical scalar path through one load, its store,
    optional address computations, and a cursor increment. Each
    register read follows the most recent write at its slot. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

inductive Phase where
  | enter
  | loading
  | storing
  | ready
  | advanced
  deriving DecidableEq

abbrev acquiring (x : Phase) := x = .loading ∨ x = .storing

inductive Action (a : Template w p) : Phase → Edits → Block → Phase → Edits → String → Prop where
  | jump : Action a k ed (.jump l) k ed l
  | below : Action a .enter ed (.branch (below p) y n) .loading ed y
  | equal : Action a .enter ed (.branch (equal p) y n) .loading ed n
  | address (allowed : acquiring k) (bound : index w p ed dest e) (slot : Slot a x i) :
      Action a k ed (.assign x e l) k ((i,.address dest)::ed) l
  | sample (cond : accesses w p ed false g t) (act : t.action = .load x) (slot : Slot a x i false) :
      Action a .loading ed (.byte g t) .storing ((i,.sample)::ed) t.success
  | store (cond : accesses w p ed true g t) (act : t.action = .store x) (src : byte w ed x) :
      Action a .storing ed (.byte g t) .ready ed t.success
  | checked (d : Bool) (allow : acquiring k) (operand : l = (p.side d).base.expr ∨ l = word p.window.cursor)
      (sum : index w p ed d r) : Action a k ed (.branch (.binary .le l r) y n) k ed y
  | offset (d : Bool) (amount : UInt64) (allow : acquiring k) (known : (p.side d).base = .fixed amount) :
      Action a k ed (.branch (p.window.canAdd amount) y n) k ed y
  | bump : Action a .ready ed (.branch (p.window.canAdd 1) y n) .ready ed y
  | step (unit : p.window.advances e) : Action a .ready ed (.assign p.window.cursor e l) .advanced ed l

private abbrev Edge (a : Template w p) (k : Phase) (ed : Edits) (b : Block) :=
  {t : Phase × Edits × String // Action a k ed b t.1 t.2.1 t.2.2}

private def address (a : Template w p) (k : Phase) (ed : Edits) (dst : Place) (e : Expr) (l : String) :
    Option (Edge a k ed (.assign dst e l)) := do
  if allowed : acquiring k then
    let i ← findSlot a dst
    if from_ : index w p ed false e then
      return ⟨(k,_,l),.address allowed from_ i.property⟩
    if from_ : index w p ed true e then
      return ⟨(k,_,l),.address allowed from_ i.property⟩
  none

private def sample (a : Template w p) (ed : Edits) (g : Option Expr) (t : Transfer) :
    Option (Edge a .loading ed (.byte g t)) := do
  match eq : t.action with
  | .load dst =>
    let i ← findSlot a dst false
    if ok : accesses w p ed false g t then return ⟨(.storing,_,t.success),.sample ok eq i.property⟩
    none
  | _ => none

private def commit (a : Template w p) (ed : Edits) (g : Option Expr) (t : Transfer) :
    Option (Edge a .storing ed (.byte g t)) := do
  match eq : t.action with
  | .store src =>
    if ok : accesses w p ed true g t ∧ byte w ed src then
      return ⟨(.ready,ed,t.success),.store ok.1 eq ok.2⟩
    none
  | _ => none

private def transition (a : Template w p) (k : Phase) (ed : Edits) (b : Block) : Option (Edge a k ed b) :=
  match k,b with
  | k,.jump l => some ⟨(k,ed,l),.jump⟩
  | .enter,.branch c y n =>
    if h : c = below p then some ⟨(.loading,ed,y),h.symm ▸ .below⟩
    else if h : c = equal p then some ⟨(.loading,ed,n),h.symm ▸ .equal⟩ else none
  | .ready,.branch c y _ =>
    if h : c = p.window.canAdd 1 then some ⟨(.ready,ed,y),h.symm ▸ .bump⟩ else none
  | k,.branch (.binary .le x z) y _ =>
    if h : acquiring k then [false,true].findSome? fun d =>
      if ok : (x = (p.side d).base.expr ∨ x = word p.window.cursor) ∧ index w p ed d z then
        some ⟨(k,ed,y),.checked d h ok.1 ok.2⟩
      else match known : (p.side d).base with
        | .fixed amount =>
          if eq : Expr.binary .le x z = p.window.canAdd amount then
            some ⟨(k,ed,y),eq.symm ▸ .offset d amount h known⟩ else none
        | _ => none
    else none
  | .loading,.byte g t => sample a ed g t
  | .storing,.byte g t => commit a ed g t
  | .ready,.assign dst value l =>
    if h : dst = p.window.cursor ∧ p.window.advances value then some ⟨(.advanced,ed,l),h.1.symm ▸ .step h.2⟩ else none
  | k,.assign dst value l => address a k ed dst value l
  | _,_ => none

inductive Path (a : Template w p) (final : Edits) : String → Phase → Edits → Nat → Prop where
  | done : Path a final p.fallback .advanced final 0
  | more (found : w.fetch l = some b) (turn : Action a k ed b k' es u) (tail : Path a final u k' es n) :
      Path a final l k ed (n+1)

private def path (a : Template w p) (loc : String) (ph : Phase) (ed : Edits) (fuel : Nat) :
    Option {u : Edits × Nat // Path a u.1 loc ph ed u.2} :=
  if stop : loc = p.fallback ∧ ph = .advanced then some ⟨(ed,0),stop.1.symm ▸ stop.2.symm ▸ .done⟩ else
  match fuel with
  | 0 => none
  | n+1 => do
    let ⟨b,found⟩ ← (w.fetch loc).attach
    let step ← transition a ph ed b
    let rest ← path a step.val.2.2 step.val.1 step.val.2.1 n
    return ⟨(rest.val.1,rest.val.2+1),.more found step.property rest.property⟩

structure Shape (w : Worker) (p : Plan) where
  slots : Template w p
  edits : Edits
  length : Nat
  path : Path slots edits p.fallback .enter [] length

def shape (w : Worker) (p : Plan) : Option (Shape w p) := do
  let a ← template w p
  let n ← path a p.fallback .enter [] w.blocks.length
  return ⟨a,n.val.1,n.val.2,n.property⟩

end Vive.C.Views.SpanCopy
