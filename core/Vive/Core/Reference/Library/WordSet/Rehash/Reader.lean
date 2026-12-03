-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Prepare
import Vive.Core.Reference.Library.WordSet.Rehash.Cells
import Vive.Core.Reference.Library.WordSet.Rehash.Scheme

/-! Check both selected rehash loops, all staging and
    disposal instructions, and the nested hash of each
    resident. The bound uses the old high water mark. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash

open Adapter
open WordDeque (Image)
abbrev terminal (d) := scan (Kind.stop (d:=d))
private def empty (f : Frame) (h : f.object? i=some .src) :
    Adapter.Effect (terminal false) (.releaseEmpty i) f 0 :=
  ⟨true,f.set! i .vacant,1,fun x => by
    have v : liveAt ((terminal false x).slots f) i=.ok x.val.orig.storage := (terminal false x).held h
    have zero := x.val.clear (x.val.end_.mp (picked x))
    dsimp only
    simp only [runOp,v,Image.storage,zero,Image.size,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
private def discard (d : Bool) (f : Frame) (h : f.object? i=some .orig) :
    Adapter.Effect (terminal d) (.drop i) f (if d then 0 else 1) :=
  ⟨true,f.set! i .vacant,2,fun x => by
    have v : liveAt ((terminal d x).slots f) i=.ok x.val.src.t.dir.owner := (terminal d x).held h
    dsimp only; rw [runOp,v,Env.put]; cases d <;> rfl⟩
private def cleanup (k : Kind d) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (scan k) op f m) :=
  match d,k,op,m with
  | false,.stop,.releaseEmpty i,0 => if h : f.object? i=some .src then some (empty f h) else none
  | true,.stop,.drop i,0 => if h : f.object? i=some .orig then some (discard true f h) else none
  | false,.stop,.drop i,1 => if h : f.object? i=some .orig then some (discard false f h) else none
  | _,_,_,_ => none

private def hashFrame (d : Bool) (v : Slot) := #[if d then obj .key else reg .key,v]
private def hashCall (c : Hash.Certificate d p q) : Summary (live d) p (entry (live d) q (hashFrame d zero)) 0 :=
  ⟨true,hashFrame d (reg .hash),0,c.cost,false,fun x => by
    have h := c.executes ⟨x.val.key,x.val.src.staged d,x.val.src.policy⟩
    cases d <;> exact h,by intro h; contradiction⟩
private def worker (p : Checked) : (k : Kind d) → Summarize (scan k) p
  | .word => fun q f m => do
    if h : f=hashFrame d zero ∧ m=0 then
      let c ← Hash.raw? d p q
      return h.1 ▸ h.2 ▸ hashCall c
    none
  | _ => fun _ _ _ => none

private def scanReader (p : Checked) (k : Kind d) : Reader (scan k) p where
  compare := compareLoop k
  calculate := calcLoop k
  primitive op f m := payload? k op f m <|> cleanup k op f m
  worker := worker p k
private def reader (p : Checked) : (k : Phase) → Reader (fields k) p
  | .enter s => prepare p s
  | .visit _ k => scanReader p k
private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,includes,reader p,sound⟩
abbrev Worker (p : Checked) (proc : CheckedProc) := Implementation spec p proc
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 18) (x : Input) :
    (spec x).runs p q ((price c.rate).bound x.t.top) := by
  have eq : c.rate*scheme.invariant.potential (entered x) = (price c.rate).bound x.t.top := by
    change c.rate*(x.t.top+2)=c.rate*2+c.rate*x.t.top
    rw [Nat.mul_add,Nat.add_comm]
  rw [←eq,Call.runs,Machine.frame,entry_vacant_locals vac]; exact c.runs (entered x)
def raw? (p : Checked) (proc : CheckedProc) : Option (Worker p proc) := do
  if h : VacantLocals proc 18 then
    let c ← (checker p).certify? proc
    return ⟨price c.rate,run c h⟩
  none

end Vive.Core.Reference.Library.WordSet.Rehash
