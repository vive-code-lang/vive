-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Measure

/-! Check disposal against the ordered release list in the contract.
    Storage can be freed on the empty edge while a nonempty
    receiver is returned intact. -/
namespace Vive.Core.Reference.Library.Collection

variable {c : Contract} {b : Branch c}

private theorem drop (x : Given b) {f : Frame} (slot : f.slot i=some t) (trace : b.out.trace[m]?=some (.drop t)) :
    runOp policy ((world b x).slots f) ((world b x).memory m) (.drop i)=
      .ok ⟨true,(world b x).slots (f.set! i .vacant),(world b x).memory (m+1)⟩ := by
  rw [runOp,Adapter.Structured.live (symbols b x) slot,Adapter.Env.put,follow x trace]
  rw [show t.value (symbols b x)=value x.val t from valued ..]; rfl

private def canFree (k : Form) := k.erased=.buffer || k=.sparse
private def freed (slots : Slots) (src : Nat) (m : Memory) (len cap : Nat) : Result Reference.Effect :=
  if len != 0 then .ok ⟨false,slots,m⟩ else .ok ⟨true,slots.set! src none,{m with held:=m.held-cap}⟩
private theorem free {d : Store k} (ok : canFree k) (e : liveAt slots src=.ok (Store.raw d)) :
    runOp policy slots m (.releaseEmpty src) = freed slots src m (Store.len d) (Store.cap d) := by
  cases k <;> try contradiction
  all_goals simp only [runOp,e,Store.raw,bind,Except.bind,pure,Except.pure]; rfl

private theorem owner (x : Given b) (l : Located f i) (h : l.shared=false) :
    liveAt ((world b x).slots f) i=.ok (Store.raw (x.val.store l.source)) := by rw [l.live,h]; rfl
private theorem retained (x : Given b) (l : Located f i) (h : l.shared=false ∧ canFree l.source.kind)
    (live : Question.test x.val (.empty l.source)=false) :
    runOp policy ((world b x).slots f) m (.releaseEmpty i)=.ok ⟨false,(world b x).slots f,m⟩ := by
  have nz : Store.len (x.val.store l.source)≠0 := of_decide_eq_false live
  rw [free h.2 (owner x l h.1)]; simp [freed,nz]
private theorem released (x : Given b) (l : Located f i) (h : l.shared=false ∧ canFree l.source.kind)
    (empty : Question.test x.val (.empty l.source)) (effect : b.out.trace[m]?=some (.free l.source)) :
    runOp policy ((world b x).slots f) ((world b x).memory m) (.releaseEmpty i)=
      .ok ⟨true,(world b x).slots (f.set! i .vacant),(world b x).memory (m+1)⟩ := by
  have z : Store.len (x.val.store l.source)=0 := of_decide_eq_true empty
  rw [free h.2 (owner x l h.1),z,Adapter.Env.put,follow x effect]; rfl

private def scalarDrop (t : Term) : Bool := match t with
  | .atom (.region ..) | .atom (.part ..) => true | .atom (.source s) => decide (s.kind=Form.slice) | _ => false
private theorem loan (r : Input) (h : scalarDrop t) : Reference.release (value r t) m=m := by
  rcases t with _|(_|⟨k,id⟩|_|_|_|_|_)|_|_ <;> try contradiction
  · have eq : k=.slice := of_decide_eq_true h
    subst k
    simp only [value,Adapter.Payload.value,base,Object.value,Source.encode,Store.raw,Store.slice,Reference.release]
  · simp only [value,Adapter.Payload.value,base,Object.value,Store.part,Reference.release]
  · simp only [value,Adapter.Payload.value,base,Object.value,Reference.release]

private theorem forget (x : Given b) {f : Frame} (slot : f.slot i=some t) (h : scalarDrop t) :
    runOp policy ((world b x).slots f) m (.drop i)=.ok ⟨true,(world b x).slots (f.set! i .vacant),m⟩ := by
  rw [runOp,Adapter.Structured.live (symbols b x) slot,Adapter.Env.put]
  simp only [show t.value (symbols b x)=value x.val t from valued ..,loan _ h,Adapter.Env.value,bind,Except.bind,pure,Except.pure]

def release? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .drop i => match e : f.slot i with
    | some t => if h : b.out.trace[m]?=some (.drop t) then
        some ⟨true,f.set! i .vacant,m+1,fun x => drop x e h⟩
      else if h : scalarDrop t then some ⟨true,f.set! i .vacant,m,fun x => forget x e h⟩ else none
    | _ => none
  | .releaseEmpty i => do
    let l ← locate? f i
    if h : l.shared=false ∧ canFree l.source.kind then
      let ⟨ok,known⟩ ← ask b (.empty l.source)
      match ok with
      | false => return ⟨false,f,m,fun x => retained x l h (known x)⟩
      | true =>
        if e : b.out.trace[m]?=some (.free l.source) then
          return ⟨true,f.set! i .vacant,m+1,fun x => released x l h (known x) e⟩
        none
    none
  | _ => none

end Vive.Core.Reference.Library.Collection
