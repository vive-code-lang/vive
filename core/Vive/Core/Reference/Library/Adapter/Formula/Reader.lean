-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Formula

/-! Build a symbolic reader over the recorded path. Its branch
    answers come only from established entries in that trail.
    Arithmetic and leading/trailing zero counts construct terms. -/
namespace Vive.Core.Reference.Library.Adapter

namespace Formula
variable {I A V R : Type}

def calculate (v : World I A V) (op : IR.Bin) (a b : Number (Formula A)) :
    Option (Calculation (fun x => adapt (v x)) op a b) :=
  some ⟨(binary op (get a) (get b)).asNumber,fun x => by
    dsimp only; rw [asNumber_eq,eval_apply,number,number]⟩

private theorem zeros_ (v : World I A V) (x : I) (f : Template (Formula A) V) (arg_ : f.number? a = some n) :
    let e := adapt (v x)
    runOp policy (e.slots f) m (.countZeros end_ j a) =
      .ok ⟨true,e.slots (f.set! j (.word (.ref (.zeros end_ (get n))))),m⟩ := by
  let e := adapt (v x)
  have h : readArg (e.slots f) a = .ok ((get n).eval (v x).scalar) := by rw [number]; exact e.arg arg_
  dsimp only; rw [runOp,h,Env.put]; rfl

def primitive (v : World I A V) (op : Op) (f : Template (Formula A) V) (m : Nat) :
    Option (Adapter.Effect (fun x => adapt (v x)) op f m) := match op with
  | .countZeros s j a =>
    match h : f.number? a with
    | some n => some ⟨true,f.set! j (.word (.ref (.zeros s (get n)))),m,fun x => zeros_ v x f h⟩
    | none => none
  | _ => none

private theorem decision (p : World I A V) (t : Tree A R) (l : t.Leaf) (x : Input p t l)
    (h : (Test.mk op (get a) (get b),val) ∈ l.val.tests) :
    let e := world p t l x
    op.eval (e.number a) (e.number b) = val := by
  have k := Diagram.test (d := t) x.property h
  simp only [Test.run,number] at k
  exact k

def compare [DecidableEq A] (p : World I A V) (t : Tree A R) (l : t.Leaf) (op : IR.Cmp) (a b : Number (Formula A)) :
    Option (Comparison (world p t l) op a b) :=
  let test := Test.mk op (get a) (get b)
  if h : (test,true) ∈ l.val.tests then some ⟨true,fun x => decision p t l x h⟩
  else if h : (test,false) ∈ l.val.tests then some ⟨false,fun x => decision p t l x h⟩ else none

def reader [DecidableEq A] (p : Checked) (v : World I A V) (t : Tree A R) (l : t.Leaf) : Reader (world v t l) p where
  compare := compare v t l
  calculate := calculate (fun x : Input v t l => v x.val)
  primitive := primitive (fun x : Input v t l => v x.val)

end Formula

end Vive.Core.Reference.Library.Adapter
