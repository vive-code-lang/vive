-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Chunk
import ViveProofs.Renderer.Views.Mapping.Lane
import Vive.Core.Reference.Library.ByteIO.Field

/-! Relate a prefix of the bypass to the ordinary packed fields.
    With matching byte orders the original helper performs the
    disjoint region copy. Conversion uses the two parsed layouts. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Core.Reference (Memory ByteView)
variable {m : Memory} {src dst : ByteView} {p : Plan} {i n : Nat} {j : Job} {op : Shortcut}

def Separated (p : Plan) (src dst : ByteView) := p.memcpy → Separate src dst

def Progress (op : Shortcut) (host : C.ByteIO.Host) (p : Plan) (j : Job) (i n : Nat) (a b : Heap) : Prop :=
  match op with
  | .identity => a = b
  | .memcpy => C.Views.Copy.Sequence j.toJob (lo p i) (n*p.guard_.iw) a b
  | .direct left right => {p with source := left,target := right}.fields host j i a n = some b
  | .lane width rev => j.pick width (slotFor width rev (j.cap.getD 0)) i a n = some b

private theorem offsets (b : Bounds p j src dst) (same : p.source = p.target) : lo p i = hi p i := by
  unfold lo hi
  rw [←b.read,←b.written,same]

def valueOf (op : Shortcut) (p : Plan) (j : Job) (src : ByteView) (m : Memory) (i : Nat) := resultWord op j.cap (wordAt p src m i)

def updated (op : Shortcut) (p : Plan) (j : Job) (src dst : ByteView) (m : Memory) (i : Nat) :=
  written p dst m i (valueOf op p j src m i)

theorem Progress.empty : Progress op host p j i 0 heap heap := by
  cases op <;> try rfl
  unfold Progress; simp only [Nat.zero_mul]; exact .done

theorem Selected.shared (sel : Selected (f : Method find w p) j faster) (a : Inputs w s p j)
    (b : Window j src dst m) (op : faster.op = .identity) (live : 0 < src.length) : src = dst := by
  have fit := sel.shape.2.2.1
  rw [op] at fit
  have e : Encodes j.input dst :=
    (Option.some.inj (a.source.symm.trans (fit.2 ▸ a.target))).symm ▸ b.dest
  have len := b.source.length.symm.trans e.length
  have atZero := Option.some.inj
    ((b.source.position (i:=0) live).symm.trans (e.position (i:=0) (len ▸ live)))
  obtain ⟨_,_,_,rfl⟩ := b.source.stored
  obtain ⟨_,_,_,rfl⟩ := e.stored
  cases len
  cases atZero
  rfl

theorem Progress.step (shared : op = .identity → 0 < src.length → src = dst)
    (cond_ : LaneGate op j.cap) (same : op.fitted p) (apart : op = .memcpy → Separate src dst)
    (b : Bounds p j src dst) (span : Window j src dst m) (more : i < j.size p)
    (rest : Progress op host p j (i+1) n (updated op p j src dst m i).regions h) :
    Progress op host p j i (n+1) m.regions h := by
  cases op with
  | identity =>
    have fit := b.fitsRead more
    have width := (ByteIO.width p.source).1
    have views := shared rfl (by omega)
    subst dst
    unfold Progress updated written valueOf resultWord wordAt at rest
    rw [←offsets b same.1, ←same.1, Core.Reference.Library.ByteIO.Field.write_after_read span.input _ fit] at rest
    exact rest
  | memcpy =>
    have pos := offsets (i:=i) b same
    have dst_ := b.fitsWrite more
    rw [←pos,←same] at dst_
    have field := copiedField span (apart rfl) (b.fitsRead more) dst_
    unfold Progress updated written valueOf resultWord wordAt at rest
    rw [b.nextRead,←pos,←same] at rest
    unfold Progress
    rw [Nat.succ_mul,Nat.add_comm (n*p.guard_.iw),←b.read]
    rw [←b.read] at rest
    exact append field rest
  | direct left right =>
    obtain ⟨rfl,rfl⟩ := same
    change p.fields host j (i+1) _ n = some h at rest
    change p.fields host j i _ (n+1) = _
    rw [Plan.fields,input b span more,Option.bind_eq_bind,Option.some_bind,output b span more]
    exact rest
  | lane width rev =>
    obtain ⟨shift,cap,valid⟩ := cond_ _ _ rfl
    obtain ⟨byte,load,store⟩ := picked b span more same valid
    change j.pick width _ i _ _ = _
    simp only [cap,Option.getD_some,Job.pick,load,Option.bind_eq_bind,Option.some_bind,store]
    simpa only [Progress,updated,valueOf,resultWord,cap,Option.getD_some] using rest

theorem separated (sel : Selected (c : Method find w p) j faster) (apart : Separated p src dst)
    (mode : faster.op = .memcpy) : Separate src dst :=
  apart (by simp [Plan.memcpy,sel.picked,mode])

private theorem distinct (span : Window j src dst m) (apart : Separate src dst) (n : j.count.toNat ≤ src.length)
    (k : j.count.toNat ≤ dst.length) : j.toJob.disjoint := by
  rcases span.source.location with rd|⟨rd,_⟩ <;> rcases span.dest.location with wr|⟨wr,_⟩ <;>
    simp [Copy.Job.disjoint,rd,wr]
  exact (apart.bounds n k).imp (span.source.distinct span.dest) id

theorem Progress.done (cond_ : LaneGate op j.cap) (b : Bounds p j src dst) (span : Window j src dst m) (same : op.fitted p)
    (apart : op = .memcpy → Separate src dst) (ok : Progress op host p j 0 (j.size p) m.regions h) :
    op.perform p host j m.regions = some h := by
  cases op with
  | identity => exact congrArg some ok
  | direct _ _ => exact ok
  | lane width rev =>
    obtain ⟨shift,cap,_⟩ := cond_ _ _ rfl
    simpa [Shortcut.perform,Progress,cap] using ok
  | memcpy =>
    have capacity := b.capacity
    rw [←offsets b same,b.length] at capacity
    have safe := distinct span (apart rfl) (Nat.le_of_eq b.count) capacity
    simp only [Shortcut.perform,safe,if_true]
    apply copied
    change C.Views.Copy.Sequence _ (0*_) (lo p (j.size p)) _ _ at ok
    simpa [b.length] using ok

end ViveProofs.Renderer.Views.Mapping
