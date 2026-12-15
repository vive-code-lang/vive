-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Chunks

/-! Follow each caller to its selected edit. A full-width fill
    also has to refuse values above 255 before any byte access. -/
namespace Vive.Core.Reference.Library.Bytes.Edit

open Adapter
def input (q) := Loop.frame q .vacant
def out (q) := Loop.frame q (Loop.num .size)
def env (q : Query) (x : Request) :=
  { Loop.world (Loop.enter q x #[]) with
    units := units q x.v
    memory := fun n => if n=0 then x.m else final q x }
private def pattern (q : Query) : Pattern Loop.Key Unit := ⟨input q,true,out q,1⟩
private theorem meaning (q : Query) (x : Request) : (pattern q).eval (env q x) = spec q x := by cases q <;> rfl
private def choose (p : Checked) (proc : CheckedProc) (q : Query) : Option (Implementation (spec q) p proc) :=
  match q with
  | .fill => Loop.kernel? p proc .fill
  | .reverse => Loop.kernel? p proc .reverse <|> Loop.packed? p proc

private def reader (p : Checked) (q : Query) : Reader (env q) p where
  worker := (pattern q).worker id (meaning q) (fun proc => choose p proc q)
  compare op a b := (Loop.compare q .enter op a b).map fun c => ⟨c.val,fun r => c.property (Loop.enter q r #[])⟩

structure Wide where
  v : ByteView
  b : UInt64
  large : ¬b≤255
  policy : RunPolicy
  m : Memory
def wide (w : Wide) : Env Loop.Key Unit where
  scalar _ := w.b
  object _ := .byteView w.v
  memory _ := w.m
  policy := w.policy
private def invalid (p : Checked) : Reader wide p where
  compare op a b := match op,a,b with
    | .le,.ref .given,.lit 255 => some ⟨false,fun x => decide_eq_false x.large⟩
    | _,_,_ => none
abbrev Reject (p : Checked) (proc : CheckedProc) := CheckedReturn wide p proc (input .fill) (input .fill) false true 0 0
inductive Form where | wide | byte | reverse
def Form.query : Form → Query | .reverse => .reverse | _ => .fill

def form? (proc : CheckedProc) : Option Form :=
  let carrier : Ty → Ty := fun t => match t with | .integer (.fixed _ ⟨false,.u64⟩) => .word | _ => t
  let args : List (Ty × Bool) := proc.decl.args.map (fun a => (carrier a.ty,a.live))
  match args with
  | [(.mutbytes,true),(.word,true),(.word,false)] => some .wide
  | [(.mutbytes,true),(.integer (.interval _ 0 255),true),(.word,false)] => some .byte
  | [(.mutbytes,true),(.word,false)] => some .reverse
  | _ => none

private def check (p : Checked) (proc : CheckedProc) : Form → Type
  | .wide => Reject p proc
  | _ => Unit
private def check? (p : Checked) (proc : CheckedProc) : (f : Form) → Option (check p proc f)
  | .wide => (invalid p).check proc (input .fill) (input .fill) false true
  | .byte | .reverse => some ()

structure Certificate (p : Checked) (proc : CheckedProc) (f : Form) where
  signature : form? proc = some f
  worker : Implementation (spec f.query) p proc
  preflight : check p proc f

def certify? (p : Checked) (proc : CheckedProc) : Option ((f : Form) × Certificate p proc f) := do
  let ⟨f,shape⟩ ← (form? proc).attach
  let q := f.query
  let h ← (reader p q).check proc (input q) (out q) true (final:=1)
  let no ← check? p proc f
  return ⟨f,shape,⟨h.cost,fun x => by rw [←meaning]; exact h.executes x⟩,no⟩

theorem Certificate.rejects (c : Certificate p proc .wide) (w : Wide) :
    let f := fields .fill (view w.v) (word w.b) none
    Returns p w.policy (show Reject p proc from c.preflight).cost.fixed (Machine.frame proc f) w.m false f w.m ∧
      Preflight w.policy (Machine.frame proc f) w.m :=
  ⟨c.preflight.executes w,c.preflight.preflight rfl w⟩

end Vive.Core.Reference.Library.Bytes.Edit
