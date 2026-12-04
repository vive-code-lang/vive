-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Chunk
import ViveProofs.Renderer.Views.Mapping.Commit
import ViveProofs.Renderer.Views.Mapping.Choose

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
  | .memcpy => C.Views.Copy.Sequence j.toJob (lo p i) (n*p.guard_.iw) a b
  | .direct left right => {p with source := left,target := right}.fields host j i a n = some b

private theorem offsets (b : Bounds p j src dst) (same : p.source = p.target) : lo p i = hi p i := by
  unfold lo hi
  rw [←b.read,←b.written,same]

def updated (p : Plan) (src dst : ByteView) (m : Memory) (i : Nat) :=
  written p dst m i (wordAt p src m i)

theorem Progress.empty : Progress op host p j i 0 heap heap := by
  cases op
  · unfold Progress; simp only [Nat.zero_mul]; exact .done
  · rfl

theorem Progress.step (same : op.fitted p) (apart : op = .memcpy → Separate src dst)
    (b : Bounds p j src dst) (span : Window j src dst m) (more : i < j.size p)
    (rest : Progress op host p j (i+1) n (updated p src dst m i).regions h) :
    Progress op host p j i (n+1) m.regions h := by
  cases op with
  | memcpy =>
    have pos := offsets (i:=i) b same
    have dst_ := b.fitsWrite more
    rw [←pos,←same] at dst_
    have field := copiedField span (apart rfl) (b.fitsRead more) dst_
    unfold Progress updated written wordAt at rest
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

theorem separated (sel : Selected (c : Method find w p) j faster) (apart : Separated p src dst)
    (mode : faster.op = .memcpy) : Separate src dst :=
  apart (by simp [Plan.memcpy,sel.picked,mode])

private theorem distinct (span : Window j src dst m) (apart : Separate src dst) (n : j.count.toNat ≤ src.length)
    (k : j.count.toNat ≤ dst.length) : j.toJob.disjoint := by
  rcases span.source.location with rd|⟨rd,_⟩ <;> rcases span.dest.location with wr|⟨wr,_⟩ <;>
    simp [Copy.Job.disjoint,rd,wr]
  exact apart.bounds n k

theorem Progress.done (b : Bounds p j src dst) (span : Window j src dst m) (same : op.fitted p)
    (apart : op = .memcpy → Separate src dst) (ok : Progress op host p j 0 (j.size p) m.regions h) :
    op.perform p host j m.regions = some h := by
  cases op with
  | direct _ _ => exact ok
  | memcpy =>
    have capacity := b.capacity
    rw [←offsets b same,b.length] at capacity
    have safe := distinct span (apart rfl) (Nat.le_of_eq b.count) capacity
    simp only [Shortcut.perform,safe,if_true]
    apply copied
    change C.Views.Copy.Sequence _ (0*_) (lo p (j.size p)) _ _ at ok
    simpa [b.length] using ok

end ViveProofs.Renderer.Views.Mapping
