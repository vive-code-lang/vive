-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Prepare
import Vive.Core.Reference.Library.WordSet.Rehash.Cells
import Vive.Core.Reference.Library.WordSet.Rehash.Scheme

/-! Check both selected rehash loops, all staging and
    disposal instructions, and the nested hash of each
    resident. A move pays for the slot and the resident hash. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
open WordDeque (Image)
variable (K) in
abbrev terminal (d) := scan K (Kind.stop (d:=d))
private def empty (f : Frame) (h : f.object? i=some .src) :
    Adapter.Effect (terminal K false) (.releaseEmpty i) f 0 :=
  ⟨true,f.set! i .vacant,1,fun x => by
    have v : liveAt ((terminal K false x).slots f) i=.ok x.val.orig.storage := (terminal K false x).held h
    have zero := x.val.clear (x.val.end_.mp (picked x))
    dsimp only
    simp only [runOp,v,Image.storage,zero,Image.size,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
private def discard (d : Bool) (f : Frame) (h : f.object? i=some .orig) :
    Adapter.Effect (terminal K d) (.drop i) f (if d then 0 else 1) :=
  ⟨true,f.set! i .vacant,2,fun x => by
    have v : liveAt ((terminal K d x).slots f) i=.ok x.val.src.t.dir.owner := (terminal K d x).held h
    dsimp only; rw [runOp,v,Env.put]; cases d <;> rfl⟩
private def cleanup (k : Kind d) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (scan K k) op f m) :=
  match d,k,op,m with
  | false,.stop,.releaseEmpty i,0 => if h : f.object? i=some .src then some (empty f h) else none
  | true,.stop,.drop i,0 => if h : f.object? i=some .orig then some (discard true f h) else none
  | false,.stop,.drop i,1 => if h : f.object? i=some .orig then some (discard false f h) else none
  | _,_,_,_ => none

private def hashFrame (d : Bool) (v : Slot) := #[if d then obj .key else obj .held,v]
private def hashCall (c : Hash.Certificate d p q K) : Summary (live K d) p (entry (live K d) q (hashFrame d zero)) 0 :=
  ⟨true,hashFrame d (reg .hash),0,c.cost,false,fun x => by
    have h := c.executes ⟨x.val.key,x.val.src.staged d,x.val.src.policy⟩
    have eq : (live K d x).units=Key.work x.val.key := by
      change charge x.val.todo.head?.join = _
      rw [x.val.word_ (picked x)];rfl
    dsimp only; rw [eq]
    cases d <;> exact h,by intro h; contradiction⟩
section
variable [Hash.Select K]
private def worker (p : Checked) : (k : Kind d) → Summarize (scan K k) p
  | .word => fun q f m => do
    if h : f=hashFrame d zero ∧ m=0 then
      let c ← Hash.Select.read? (K:=K) d p q
      return h.1 ▸ h.2 ▸ hashCall c
    none
  | _ => fun _ _ _ => none

private def scanReader (p : Checked) (k : Kind d) : Reader (scan K k) p where
  compare := compareLoop k
  calculate := calcLoop k
  primitive op f m := payload? k op f m <|> cleanup k op f m
  worker := worker p k
private def reader (p : Checked) : (k : Phase) → Reader (fields K k) p
  | .enter s => prepare p s
  | .visit _ k => scanReader p k
private def checker (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,includes,reader p,sound⟩
end

abbrev Worker (p : Checked) (proc : CheckedProc) (K : Type := UInt64) [Key K] :=
  Implementation (spec (K:=K)) p proc
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 12) (x : Input K) :
    (spec x).runs p q ((price c.rate).bound (work x.t.slots)) := by
  have eq : c.rate*(scheme K).invariant.potential (entered x) = (price c.rate).bound (work x.t.slots) := by
    change c.rate*(work x.t.slots+2)=c.rate*2+c.rate*work x.t.slots
    rw [Nat.mul_add,Nat.add_comm]
  rw [←eq,Call.runs,Machine.frame,entry_vacant_locals vac]; exact c.runs (entered x)
def raw? [Hash.Select K] (p : Checked) (proc : CheckedProc) : Option (Worker p proc K) := do
  if h : VacantLocals proc 12 then
    let c ← (checker (K:=K) p).certify? proc
    return ⟨price c.rate,run c h⟩
  none

end Vive.Core.Reference.Library.WordSet.Rehash
