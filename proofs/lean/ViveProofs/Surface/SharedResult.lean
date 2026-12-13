-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Image
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Result
import Vive.Core.Reference.ByteOrigin.Ground
import Vive.Core.Reference.ByteOrigin.Route

/-! Follow a shared result back to its input in the observed worker.
    The analysis carries one slot and a flag. The projection trail and
    its concrete operands exist only in the proof. -/
namespace ViveProofs.Surface.SharedResult
open Vive.Core Vive.Compiler.Correspondence Framed Reference Frame.Order
open FrameOccupancy.Composition (resident)

/-- Opening a byte input with its full extent preserves even the empty descriptor. -/
theorem whole_bytes (parent : readByteView s src = .ok view)
    (width : readArg s count = .ok n) (extent : n.toNat = view.length) :
    runOp policy s m (.openWindow ⟨dst,src,.lit 0,count,none⟩) =
      .ok ⟨true,s.set! dst (some (.byteView view)),m⟩ := by
  have zero : readArg s (.lit 0) = .ok 0 := rfl
  simp [runOp,readWindowStart,parent,width,zero,extent,ByteView.window,bind,Except.bind,pure,Except.pure]

/-- Keeping the element type preserves the original count and byte address. -/
theorem whole_typed (parent : readByteView s src = .ok view)
    (width : readArg s count = .ok n) (extent : n.toNat = view.length) :
    runOp policy s m (.object (.view dst src (.lit 0) count ⟨layout,.same⟩)) =
      .ok ⟨true,s.set! dst (some (.byteView view)),m⟩ := by
  have zero : readArg s (.lit 0) = .ok 0 := rfl
  simp [runOp,objectOp,parent,width,zero,extent,ObjectShape.Opening.byElement,bind,Except.bind,pure,Except.pure]
  rfl

/-- The same opening on a valid slice preserves its backing and both indices. -/
theorem whole_slice (parent : liveAt s src = .ok (.slice xs lo hi))
    (valid : lo ≤ hi) (bound : hi ≤ xs.size)
    (width : readArg s count = .ok n) (extent : n.toNat = hi - lo) :
    runOp policy s m (.openSlice dst src (.lit 0) count) =
      .ok ⟨true,s.set! dst (some (.slice xs lo hi)),m⟩ := by
  have zero : readArg s (.lit 0) = .ok 0 := rfl
  simp [runOp,parent,width,zero,extent,Span.project,Subarray.size,Array.toSubarray,valid,bound,bind,Except.bind,pure,Except.pure]

structure Cursor where
  slot : Nat
  image : Bool
  deriving DecidableEq, Hashable

/-- One observed read. The flag distinguishes a retained image from its source. -/
inductive Selection (s : Slots) : Op → Cursor → Cursor → Reference.Value → Reference.Value → Prop where
  | field (read : Custody.select raw path = .ok item) :
      Selection s (.borrow dst src path) ⟨src,false⟩ ⟨dst,false⟩ raw (.reference item)
  | cell (pos : readArg s index = .ok i) (read : resident raw i.toNat = some item) :
      Selection s (.borrowCell dst src index) ⟨src,false⟩ ⟨dst,false⟩ raw (.reference item)
  | slice (read : Grants.Image s raw m (.slice first count) item m') :
      Selection s (.openSlice dst src first count) ⟨src,false⟩ ⟨dst,false⟩ raw item
  | retain (image : sharedOctets raw = .ok view) :
      Selection s (.host (.shareBytes dst src)) ⟨src,false⟩ ⟨dst,true⟩ raw (.byteView view)
  | part (off : readArg s a = .ok i) (count : readArg s b = .ok n)
      (part : parent.window i.toNat n.toNat = some child)
      (op_ : (∃ o, op = .object (.view dst src a b o)) ∨ op = .openWindow ⟨dst,src,a,b,none⟩) :
      Selection s op ⟨src,true⟩ ⟨dst,true⟩ (.byteView parent) (.byteView child)

private structure Transfer (op : Op) (ok : Bool) where
  src : Cursor
  dst : Cursor
  read : ∀ {g decl policy s e t}, Performs g decl policy s op e ok t → dst.slot < s.size →
    ∃ raw v, ok = true ∧ liveAt s src.slot = .ok raw ∧ Selection s op src dst raw v ∧ liveAt t dst.slot = .ok v

private theorem descriptor {s : Slots} (read : readByteView s src = .ok v) : liveAt s src = .ok (.byteView v) := by
  obtain ⟨_,live,get⟩ := Result.bind_ok read
  split at get <;> cases get
  exact live

private def transfer (op : Op) (ok : Bool) : Option (Transfer op ok) :=
  match op with
  | .borrow dst src path => some ⟨⟨src,false⟩,⟨dst,false⟩,fun step bound => by
      cases step with
      | denied no => contradiction
      | scheduled obs => cases obs
      | primitive raw =>
        obtain ⟨_,get,done⟩ := Result.bind_ok raw
        cases done
        rw [Custody.read_select] at get
        obtain ⟨_,live,read⟩ := Result.bind_ok get
        exact ⟨_,_,rfl,live,.field read,liveAt_set_self bound _⟩⟩
  | .borrowCell dst src index => if yes : ok then some ⟨⟨src,false⟩,⟨dst,false⟩,fun step bound => by
      cases step with
      | denied no => contradiction
      | scheduled obs => cases obs
      | primitive raw =>
        obtain ⟨root,i,live,pos,held⟩ := Indexed.Cells.borrowed raw
        rcases held with ⟨_,read,rfl⟩|⟨_,rfl⟩
        · exact ⟨_,_,rfl,live,.cell pos read,liveAt_set_self bound _⟩
        · contradiction⟩ else none
  | .openSlice dst src first count => if yes : ok then some ⟨⟨src,false⟩,⟨dst,false⟩,fun step bound => by
      subst ok
      obtain ⟨_,_,ran,accept,rfl,rfl⟩ := Grants.Method.executed (method:=.slice first count) step
      obtain ⟨_,_,live,read,put⟩ := Grants.Method.image (c:=.slice first count) ran accept
      rw [put]
      exact ⟨_,_,rfl,live,.slice read,liveAt_set_self bound _⟩⟩ else none
  | .host (.shareBytes dst src) => some ⟨⟨src,false⟩,⟨dst,true⟩,fun step bound => by
      cases step with
      | denied no => contradiction
      | scheduled obs => cases obs
      | primitive raw =>
        obtain ⟨_,_,live,read,rfl⟩ := FrameOccupancy.Composition.shared_issued raw
        exact ⟨_,_,rfl,live,.retain read,liveAt_set_self bound _⟩⟩
  | .object (.view dst src a b opening) =>
    if h : ok ∧ opening.byElement ∧ opening.layout.size = 1 then some ⟨⟨src,true⟩,⟨dst,true⟩,fun step bound => by
      cases step with
      | denied no => contradiction
      | scheduled obs => cases obs
      | primitive raw =>
        obtain ⟨parent,read,more⟩ := Result.bind_ok raw
        obtain ⟨i,off,more⟩ := Result.bind_ok more
        obtain ⟨n,len,done⟩ := Result.bind_ok more
        dsimp only at done
        rw [if_pos h.2.1,h.2.2] at done
        simp only [Nat.mul_one,ite_self] at done
        split at done
        · cases done; cases h.1
        · rename_i fits
          cases done
          refine ⟨_,_,rfl,descriptor read,.part off len ?_ (.inl ⟨_,rfl⟩),liveAt_set_self bound _⟩
          simp [ByteView.window, show ¬i.toNat + n.toNat > parent.length by omega]⟩ else none
  | .openWindow ⟨dst,src,a,b,none⟩ => if yes : ok then some ⟨⟨src,true⟩,⟨dst,true⟩,fun step bound => by
      cases step with
      | denied no => contradiction
      | scheduled obs => cases obs
      | primitive raw =>
        obtain ⟨parent,read,more⟩ := Result.bind_ok raw
        obtain ⟨_,len,more⟩ := Result.bind_ok more
        obtain ⟨_,start,done⟩ := Result.bind_ok more
        obtain ⟨i,off,present⟩ := Result.bind_ok start
        cases present
        split at done
        · rename_i child range
          cases done
          exact ⟨_,_,rfl,descriptor read,.part off len range (.inr rfl),liveAt_set_self bound _⟩
        · cases done; contradiction⟩ else none
  | _ => none

variable {g : Checked} {q : CheckedProc} {policy : RunPolicy} {initial : Slots}

/-- A shared input named by the result in the worker declaration. -/
def named (q : CheckedProc) (dst src : Nat) : Bool :=
  q.decl.args[dst]?.any fun r => !r.live && r.ty == .bytes &&
    q.decl.args[src]?.any fun a => a.live && a.ty.storedByteRoot && r.roots.contains a.name

private def untouched (i : Nat) : Instr → Bool
  | .step op .. => Frame.Homes.stable op i
  | _ => true

/-- Each selection records the executed instruction and its reads.
    Other steps must preserve the slot currently holding the selected value. -/
inductive Trail (g : Checked) (q : CheckedProc) (policy : RunPolicy) (initial : Slots) (root : Nat) :
    Nat → Slots → List Event → Cursor → Reference.Value → Prop where
  | input (live : liveAt initial root = .ok v) : Trail g q policy initial root 0 initial [] ⟨root,false⟩ v
  | jump (path : Trail g q policy initial root i s log k v) (hit : q.code[i]? = some (.jump j)) :
      Trail g q policy initial root j s log k v
  | act (path : Trail g q policy initial root i s log a v) (hit : q.code[i]? = some (.step op y n))
      (ran : Performs g q.decl policy s op e tag t)
      (read : (tag = true ∧ Selection s op a b v w) ∨ (a = b ∧ v = w ∧ Frame.Homes.stable op a.slot))
      (live : liveAt t b.slot = .ok w) :
      Trail g q policy initial root (if tag then y else n) t (log ++ [e]) b w

theorem Trail.live (t : Trail g q policy initial root pc s log k v) : liveAt s k.slot = .ok v := by
  induction t <;> assumption

/-- The issued value belongs to the same worker, execution prefix and input. -/
inductive Issued (g : Checked) (q : CheckedProc) (policy : RunPolicy) (initial : Slots) (root : Nat)
    (log : List Event) (view : ByteView) : Prop where
  | at_ (source : Trail g q policy initial root pc s events ⟨src,false⟩ raw)
    (site : q.code[pc]? = some (.step (.host (.shareBytes dst src)) y n))
    (ran : Performs g q.decl policy s (.host (.shareBytes dst src)) e true t)
    (earlier : (events ++ [e]) <+: log)
    (issued : sharedOctets raw = .ok image) (fits : ByteOrigin.Within image view)

theorem Issued.held (at_ : Issued g q policy initial root log view) : ByteOrigin.Held view := by
  cases at_ with
  | at_ _ _ _ _ read within => exact ⟨_,_,read,within⟩

private theorem Issued.extend (at_ : Issued g q policy initial root log view) (part : ByteOrigin.Within view child) :
    Issued g q policy initial root (log ++ [e]) child := by
  cases at_ with
  | at_ source site act pref read within =>
    exact .at_ source site act (pref.trans (List.prefix_append ..)) read (within.then part)

theorem Trail.image (t : Trail g q policy initial root pc s log k v) (image : k.image = true) :
    ∃ view, v = .byteView view ∧ Issued g q policy initial root log view := by
  induction t with
  | input => contradiction
  | jump _ _ ih => exact ih image
  | act before site act edge slot ih =>
    rcases edge with ⟨rfl,step⟩|⟨rfl,rfl,_⟩
    · cases step <;> try contradiction
      case retain read => exact ⟨_,rfl,.at_ before site act (by simp) read (.refl _)⟩
      case part _ _ part _ =>
        obtain ⟨_,eq,issued⟩ := ih rfl
        cases eq
        exact ⟨_,rfl,issued.extend (ByteView.window_within part)⟩
    · obtain ⟨_,value,issued⟩ := ih image
      exact ⟨_,value,issued.extend (.refl _)⟩

private theorem fixed (h : q.code.all (untouched root)) (run : Actual g q policy initial pc s log)
    (live : liveAt s root = .ok v) : Trail g q policy initial root pc s log ⟨root,false⟩ v := by
  induction run with
  | start => exact .input live
  | jump _ hit ih => exact .jump (ih live) hit
  | @act i slots events op y n e tag t past hit perform ih =>
    obtain ⟨index,step⟩ := Array.getElem?_eq_some_iff.mp hit
    have same := Array.all_eq_true.mp h i index
    rw [step] at same
    have was := Frame.Lifetime.unchanged (key:=.reg root) perform same
    exact .act (ih (was.symm.trans live)) hit perform (.inr ⟨rfl,rfl,same⟩) live
  | localTransfer _ no => contradiction

private def tick (q : CheckedProc) (dst : Nat) (op : Op) (ok : Bool) (k : Option Cursor) : Option Cursor :=
  let keep := k.filter fun s => Frame.Homes.stable op s.slot
  match transfer op ok with
  | none => keep
  | some link =>
    if link.dst.slot < q.decl.slots.length ∧ (k = some link.src ∨
        (link.src.image = false ∧ named q dst link.src.slot ∧ q.code.all (untouched link.src.slot))) then
      some link.dst
    else keep

private def consumer (q : CheckedProc) (dst : Nat) : Consumer (Option Cursor) :=
  ⟨dst,none,tick q dst,fun k => k == some ⟨dst,true⟩⟩

private theorem follows (width : initial.size = q.decl.slots.length)
    (run : Actual g q policy initial pc s log) :
    ∃ k, (consumer q dst).Seen g q pc k ∧ ∀ pos, k = some pos →
      ∃ root v, named q dst root ∧ Trail g q policy initial root pc s log pos v := by
  induction run with
  | start => exact ⟨_,.initial,by simp [consumer]⟩
  | jump _ hit ih =>
    obtain ⟨k,seen,pick⟩ := ih
    refine ⟨k,seen.jump hit,fun pos eq => ?_⟩
    obtain ⟨root,v,decl,path⟩ := pick pos eq
    exact ⟨root,v,decl,.jump path hit⟩
  | @act i slots events op y n e tag t past hit perform ih =>
    obtain ⟨k,seen,pick⟩ := ih
    refine ⟨_,seen.act hit perform,fun pos eq => ?_⟩
    have keep (save : k.filter (fun s => Frame.Homes.stable op s.slot) = some pos) :
        ∃ root v, named q dst root ∧ Trail g q policy initial root (if tag then y else n) t (events++[e]) pos v := by
      obtain ⟨was,stable⟩ := Option.filter_eq_some.mp save
      obtain ⟨root,v,decl,path⟩ := pick pos was
      have live := (Frame.Lifetime.unchanged (key:=.reg pos.slot) perform stable).trans path.live
      exact ⟨root,v,decl,.act path hit perform (.inr ⟨rfl,rfl,stable⟩) live⟩
    simp only [consumer,tick] at eq
    split at eq
    · exact keep eq
    · rename_i link _
      split at eq
      · rename_i admitted
        cases Option.some.inj eq
        obtain ⟨raw,v,yes,live,edge,slot⟩ := link.read perform (by rw [past.size,width]; exact admitted.1)
        obtain ⟨root,decl,path⟩ : ∃ root, named q dst root ∧ Trail g q policy initial root i slots events link.src raw := by
          rcases admitted.2 with was|⟨source,decl,stable⟩
          · obtain ⟨root,x,h,path⟩ := pick _ was
            cases Except.ok.inj (path.live.symm.trans live)
            exact ⟨root,h,path⟩
          · have first : link.src = ⟨link.src.slot,false⟩ := by rw [←source]
            exact ⟨link.src.slot,decl,first.symm ▸ fixed stable past live⟩
        exact ⟨root,v,decl,.act path hit perform (.inl ⟨yes,edge⟩) slot⟩
      · exact keep eq
  | localTransfer _ no => contradiction

/-- Every successful path leads from a named input to the returned descriptor. -/
def Returns (g : Checked) (q : CheckedProc) (dst : Nat) : Prop :=
  ∀ policy initial pc s log, initial.size = q.decl.slots.length →
    Actual g q policy initial pc s log → q.code[pc]? = some (.ret true) →
    ∃ root view, named q dst root ∧ Trail g q policy initial root pc s log ⟨dst,true⟩ (.byteView view) ∧
      liveAt s dst = .ok (.byteView view) ∧ Issued g q policy initial root log view

/-- Check a single result using the operand reader. Restart the trail at a
    named input only when no instruction can replace that input. -/
def check (g : Checked) (q : CheckedProc) (dst : Nat) : Result (PLift (Returns g q dst)) := do
  if q.decl.nativeLeaf.isSome || q.code.isEmpty then throw "expected a local worker"
  let ok ← (consumer q dst).checkAt g q (fun pc => q.code[pc]? matches some (.ret true))
    "cannot trace this result to a named storage input"
  return ⟨by
    intro policy initial pc s log width run exit_
    obtain ⟨k,seen,read⟩ := follows (dst:=dst) width run
    have ready := ok.down _ _ seen (by simp [exit_])
    obtain ⟨root,_,named_,path⟩ := read ⟨dst,true⟩ (eq_of_beq ready)
    obtain ⟨view,rfl,held⟩ := path.image rfl
    exact ⟨root,view,named_,path,path.live,held⟩⟩

end ViveProofs.Surface.SharedResult
