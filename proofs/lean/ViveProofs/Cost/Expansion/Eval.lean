-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Normalized

/-! A finite operational derivation records the exact frames entered, maximum nesting, prepared rows and total raw rows offered for eligibility screening. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

/-- A selected direct call can test the child’s raw rows for
    operations incompatible with sharing its frame. -/
def offered (ctx : Context) (line : Line) :=
  let size := fun (x : String) => (ctx.declarations[x]?.map (·.body.size)).getD 0
  Inlining.charge (Inlining.descendants ctx size) line

structure Work where
  frames : Nat := 0
  depth : Nat := 0
  inputs : Nat := 0
  prepared : Nat := 0
  screened : Nat := 0
  deriving Repr

def Work.frame (d : Declaration) (w : Work) : Work :=
  {w with frames := w.frames+1,depth := w.depth+1,inputs := d.body.size + w.inputs}

def Work.query (ctx : Context) (line : Line) (w : Work) : Work :=
  {w with prepared := w.prepared+1,screened := offered ctx line + w.screened}

def Work.join (x y : Work) : Work :=
  ⟨x.frames+y.frames,max x.depth y.depth,x.inputs+y.inputs,x.prepared+y.prepared,x.screened+y.screened⟩

abbrev Continuation := Option (String × String)
abbrev Result := EStateM.Result String State Unit

def open_ (ctx : Context) (d : Declaration) (slots : Names) (ret : Continuation) :=
  let data := contents ctx d ret
  activate d data.1 data.2 slots ret

def body (ctx : Context) (d : Declaration) (ret : Continuation) := (contents ctx d ret).2.toList

mutual
  /-- Finite evaluation of one frame, ending in success or the first
      failure. The subtree includes only calls actually expanded. -/
  inductive Eval (ctx : Context) : Declaration → Names → Continuation → State → Work → Result → Prop where
    | stopped (refused : open_ ctx d slots ret s = .error msg next) :
      Eval ctx d slots ret s (Work.frame d {}) (.error msg next)
    | started (ok : open_ ctx d slots ret s = .ok f next) (rows : Scan ctx f (body ctx d ret) next w out) :
      Eval ctx d slots ret s (Work.frame d w) out

  inductive Scan (ctx : Context) : Frame → List Line → State → Work → Result → Prop where
    | end_ : Scan ctx f [] s {} (.ok () s)
    | rejected (why : prepare ctx f ln s = .error msg next) :
      Scan ctx f (ln::ls) s (Work.query ctx ln {}) (.error msg next)
    | copied (raw : prepare ctx f ln s = .ok none t) (more : Scan ctx f ls t rest out) :
      Scan ctx f (ln::ls) s (Work.query ctx ln rest) out
    | failed (ok : prepare ctx f ln s = .ok (some (d,c)) t)
        (child : Eval ctx d c.bindings.slots (some c.cleanup) t w (.error msg next)) :
      Scan ctx f (ln::ls) s (Work.query ctx ln w) (.error msg next)
    | refused (ok : prepare ctx f ln s = .ok (some (d,c)) t)
        (child : Eval ctx d c.bindings.slots (some c.cleanup) t w (.ok () end_))
        (why : retire ln c end_ = .error msg next) :
      Scan ctx f (ln::ls) s (Work.query ctx ln w) (.error msg next)
    | called (ok : prepare ctx f ln s = .ok (some (d,c)) t)
        (child : Eval ctx d c.bindings.slots (some c.cleanup) t w (.ok () end_))
        (done_ : retire ln c end_ = .ok () next) (more : Scan ctx f ls next u out) :
      Scan ctx f (ln::ls) s (Work.query ctx ln (w.join u)) out
end

theorem executes (ctx : Context) (d : Declaration) (bindings : Names) (ret : Continuation) :
    expand ctx d bindings ret = (open_ ctx d bindings ret >>= fun f=>(body ctx d ret).forM (Inlining.row ctx f)) := by
  rw [Inlining.expand_eq]
  simp only [Inlining.forM_eq]
  rfl

private theorem cons (ln : Line) (ls : List Line) (ctx : Context) (f : Frame) :
    (ln::ls).forM (Inlining.row ctx f) = (Inlining.row ctx f ln >>= fun _=>ls.forM (Inlining.row ctx f)) := rfl

theorem Eval.result (run : Eval ctx d bs ret s w out) : expand ctx d bs ret s = out := by
  induction run using Eval.rec
    (motive_2 := fun f ls t _ out _=>ls.forM (Inlining.row ctx f) t = out) with
  | stopped refused => rw [executes]; simp only [bind,EStateM.bind,refused]
  | started ok _ ih => rw [executes]; simp only [bind,EStateM.bind,ok,ih]
  | end_ => rfl
  | rejected why => simp only [cons,Inlining.row,bind,EStateM.bind,why]
  | copied raw _ ih => simp only [cons,Inlining.row,bind,EStateM.bind,raw,pure,EStateM.pure,ih]
  | failed ok _ ih => simp only [cons,Inlining.row,bind,EStateM.bind,ok,ih]
  | refused ok _ why ih => simp only [cons,Inlining.row,bind,EStateM.bind,ok,ih,why]
  | called ok _ done_ _ h t => simp only [cons,Inlining.row,bind,EStateM.bind,ok,h,done_,t]

theorem Eval.unique (h : Eval ctx d bs ret s a outcome) :
    ∀ {b other}, Eval ctx d bs ret s b other → a = b ∧ outcome = other := by
  induction h using Eval.rec
    (motive_2 := fun f ls t a out _=>∀ {b other}, Scan ctx f ls t b other → a = b ∧ out = other)
  case stopped => intro _ _ k; cases k <;> simp_all
  case started ih =>
    intro _ _ k
    cases k <;> simp_all
    have same := ih (by assumption)
    simp_all
  case end_ _ _ k => cases k; exact ⟨rfl,rfl⟩
  case rejected _ _ k => cases k <;> simp_all
  case copied ih _ _ k =>
    cases k <;> simp_all
    have same := ih (by assumption)
    simp_all
  case failed ih _ _ k =>
    cases k <;> simp_all
    all_goals have same := ih (by assumption); simp_all
  case refused ih _ _ k =>
    cases k <;> simp_all
    all_goals have same := ih (by assumption); simp_all
  case called ih tail _ _ k =>
    cases k <;> simp_all
    all_goals have same := ih (by assumption); simp_all
    have next := tail (by assumption)
    simp_all

end ViveProofs.Cost.Expansion
