-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Borrowing
import Vive.Core.Reference.ElementLoan
import Vive.Core.Reference.OctetLifetime.Issue

/-! The image of the granted sequence in the Reference store. A
    dense octet loan and a typed element loan publish fresh descriptors.
    Shared octets retain their image without allocating a region.
    A slice retains its backing and projected endpoints. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
abbrev Cells := Subarray Reference.Value

def elements : Reference.Value → Result Cells
  | .record fields | .reference (.record fields) => pure fields.toArray.toSubarray
  | .buffer _ values | .reference (.buffer _ values) => pure values.toSubarray
  | .compact _ cursor | .reference (.compact _ cursor) => pure cursor.pending.toArray.toSubarray
  | .slice values lo hi => pure (values.toSubarray lo hi)
  | _ => throw "reference: expected elements for a slice"

def encoded (extent : LoanExtent) (items : Reference.Value) (n : Nat) (t : Ty) :=
  let shape := ObjectShape.array n (extent.element t)
  writeObject shape ⟨Array.replicate shape.layout.size 0⟩ 0 items

inductive Image (s : Slots) (raw : Reference.Value) (m : Memory) : Method → Reference.Value → Memory → Prop where
  | shared (contents : sharedOctets raw = .ok view) : Image s raw m .shared (.byteView view) m
  | dense (contents : OctetLifetime.Contents raw data) :
      Image s raw m .dense (.byteView ⟨m.regions.size,0,data.size⟩) {m with regions := m.regions.push data}
  | elements (payload : ElementLoan.payload extent raw = .ok (n,items)) :
      Image s raw m (.elements extent t) (.byteView ⟨m.regions.size,0,n⟩) {m with regions := m.regions.push (encoded extent items n t)}
  | slice (available : Grants.elements raw = .ok cells) (start : readArg s a = .ok i) (count : readArg s b = .ok n)
      (projected : Core.Span.project cells i.toNat n.toNat = some view) :
      Image s raw m (.slice a b) (.slice view.array view.start view.stop) m
  | view (carrier : raw = .byteView parent) (start : readArg s a = .ok i) (count : readArg s b = .ok n)
      (fits : i.toNat + n.toNat ≤ parent.length) :
      Image s raw m (.view a b opening)
        (.byteView {parent with
          start := if n.toNat == 0 then parent.start else parent.start + i.toNat * opening.val.layout.size,
          length := if opening.val.mode == .toBytes then n.toNat * opening.val.layout.size else n.toNat}) m
  | bytes (view : raw = .byteView parent) (start : readArg s a = .ok i) (count : readArg s b = .ok n)
      (projected : parent.window i.toNat n.toNat = some child) :
      Image s raw m (.bytes a b) (.byteView child) m
  | span (available : ∀ slots i, liveAt slots i = .ok raw → readWords slots i = .ok cells)
      (start : readArg s a = .ok i) (count : readArg s b = .ok n)
      (projected : Core.Span.project cells i.toNat n.toNat = some view) :
      Image s raw m (.span a b) (.span view) m

private theorem slice {s : Slots} {policy : RunPolicy} {a b : Arg}
    (ran : runOp policy s m (.openSlice dst owner a b) = .ok out) (accept : out.ok = true) :
    ∃ raw item, liveAt s owner = .ok raw ∧ Image s raw m (.slice a b) item out.mem ∧ out.slots = s.set! dst (some item) := by
  obtain ⟨raw,live,more⟩ := Result.bind_ok ran
  let finish (cells : Cells) : Result Effect := do
    let i ← readArg s a
    let n ← readArg s b
    let some v := Core.Span.project cells i.toNat n.toNat | return ⟨false,s,m⟩
    return ⟨true,s.set! dst (some (.slice v.array v.start v.stop)),m⟩
  obtain ⟨cells,have_,more⟩ : ∃ cells, elements raw = .ok cells ∧ finish cells = .ok out := by
    dsimp only at more
    split at more <;> first | contradiction | exact ⟨_,rfl,more⟩
  obtain ⟨i,first,more⟩ := Result.bind_ok more
  obtain ⟨n,count,done⟩ := Result.bind_ok more
  split at done
  · rename_i view h
    cases done
    exact ⟨raw,_,live,.slice have_ first count h,rfl⟩
  · cases done; contradiction

theorem Method.image {c : Method} (ran : runOp policy s m (c.operation dst owner) = .ok out) (accept : out.ok = true) :
    ∃ raw item, liveAt s owner = .ok raw ∧ Image s raw m c item out.mem ∧ out.slots = s.set! dst (some item) := by
  cases c with
  | shared =>
    obtain ⟨raw,_,read,contents,rfl⟩ := FrameOccupancy.Composition.shared_issued ran
    exact ⟨raw,_,read,.shared contents,rfl⟩
  | elements =>
    obtain ⟨v,n,items,read,payload,eq⟩ := ElementLoan.lent ran
    cases eq
    exact ⟨v,_,read,.elements payload,rfl⟩
  | dense =>
    obtain ⟨⟨_,_⟩,get,done⟩ := Result.bind_ok ran
    obtain ⟨v,bs,read,src,rfl,rfl⟩ := OctetLifetime.lent get
    cases done
    exact ⟨v,_,read,.dense src,rfl⟩
  | slice => exact Grants.slice ran accept
  | span =>
    obtain ⟨cells,read,more⟩ := Result.bind_ok ran
    obtain ⟨i,start,more⟩ := Result.bind_ok more
    obtain ⟨n,count,done⟩ := Result.bind_ok more
    dsimp only at done
    split at done
    · rename_i view cut
      cases done
      obtain ⟨raw,live,words⟩ := Result.bind_ok read
      exact ⟨raw,_,live,.span (fun t j hit => by
        unfold readWords
        rw [hit]
        exact words) start count cut,rfl⟩
    · cases done; contradiction
  | view a b opening =>
    obtain ⟨parent,read,more⟩ := Result.bind_ok ran
    obtain ⟨i,start,more⟩ := Result.bind_ok more
    obtain ⟨n,count,done⟩ := Result.bind_ok more
    dsimp only at done
    rw [if_pos opening.property] at done
    split at done
    · cases done; contradiction
    · rename_i fits
      cases done
      obtain ⟨val,live,get⟩ := Result.bind_ok read
      cases val <;> try contradiction
      cases get
      exact ⟨_,_,live,.view rfl start count (by omega),rfl⟩
  | bytes a b =>
    obtain ⟨v,read,more⟩ := Result.bind_ok ran
    obtain ⟨n,count,finish⟩ := Result.bind_ok more
    obtain ⟨first,start,done⟩ := Result.bind_ok finish
    obtain ⟨i,at_,ready⟩ := Result.bind_ok start
    cases ready
    split at done
    · rename_i child ok
      cases done
      obtain ⟨val,live,get⟩ := Result.bind_ok read
      cases val <;> try contradiction
      cases get
      exact ⟨_,_,live,.bytes rfl at_ count ok,rfl⟩
    · cases done; contradiction

theorem sameArg {a : Arg} (content : Frame.Lifetime.content s a = Frame.Lifetime.content t a) :
    readArg s a = readArg t a := by
  cases a with
  | lit => rfl
  | reg i =>
    change liveAt s i = liveAt t i at content
    simp only [readArg,content]

theorem Image.atCall (h : Image t raw m method item next) (same : ∀ a ∈ method.coordinates, readArg s a = readArg t a) :
    Image s raw m method item next := by
  cases h <;> constructor <;> first
    | assumption
    | rw [same _ (by simp [Method.coordinates])]; assumption

def Published (method : Method) (s : Slots) (slot : Nat) (path : Core.PlacePath) (dst : Nat)
    (log : List Frame.Order.Event) :=
  ∃ v raw item m effect, readPlace s slot path = .ok v ∧ (raw = v ∨ raw = .reference v) ∧
    Image s raw m method item effect.mem ∧ Frame.Order.Event.primitive m effect ∈ log ∧ liveAt s dst = .ok item

theorem Route.Issued.image {r : Route} (issued : r.Issued g q policy start s log) (size : start.size = q.decl.slots.length)
    (inside : r.target < q.decl.slots.length) : Published r.method s r.slot r.path r.target log := by
  obtain ⟨pc,state,events,y,n,m,e,past,hit,raw,ok,order,held,same,desc⟩ := issued
  obtain ⟨value,item,live,image,slots⟩ := r.method.image raw ok
  obtain ⟨v,ref,borrowed⟩ := held.material live
  refine ⟨v,value,item,m,e,same.read.trans ref,borrowed,?_,order.subset (by simp),?_⟩
  · exact image.atCall (fun a mem => sameArg (same _ (List.mem_cons_of_mem _ mem)))
  · rw [desc,slots]
    exact liveAt_set_self (by rwa [past.size,size]) _

end Vive.Compiler.Correspondence.Framed.Grants
