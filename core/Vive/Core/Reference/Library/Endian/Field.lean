-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Slots
import Vive.Core.Reference.Library.Adapter.Objects

/-! Loads read an in-range byte relative to the lent view. Each
    successful store advances the symbolic memory by one digit
    at the physical position required by the format. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
private theorem view (x : Input t) (f : Frame) (h : f.object? i=some (.atom none)) :
    readByteView ((env s t x).slots f) i = .ok x.val.view := by
  have given : liveAt ((env s t x).slots f) i = .ok (.byteView x.val.view) := (env s t x).held h
  rw [readByteView,given]; rfl

private theorem load (x : Input (.run w b)) (s : Format) (f : Frame) (h : f.object? i=some (.atom none))
    (a : f.number? j=some (.lit p)) (lt : p.toNat < size w) :
    let e := env s (.run w b) x
    runOp policy (e.slots f) (e.memory 0) (.byteLoad dst i j .u8) =
      .ok ⟨true,e.slots (f.set! dst (.word (.ref (.octet p.toNat)))),e.memory 0⟩ := by
  have pos : p.toNat < x.val.view.length := Nat.lt_of_lt_of_le lt (room x)
  have arg : readArg ((env s _ x).slots f) j = .ok p.toNat.toUInt64 := by
    rw [show p.toNat.toUInt64 = p from UInt64.ofNat_toNat]; exact (env s _ x).arg a
  dsimp only; rw [Bytes.load x.val.sized pos (view x f h) arg,Env.put]; rfl

private theorem store (x : Input (.run w b)) (s : Format) (f : Frame) (h : f.object? i=some (.atom none))
    (a : f.number? j=some (.lit (index s (size w) m).toUInt64)) (c : f.number? k=some (.ref (.digit m))) (lt : m<size w) :
    let e := env s (.run w b) x
    runOp policy (e.slots f) (e.memory m) (.byteStore i j k .u8) = .ok ⟨true,e.slots f,e.memory (m+1)⟩ := by
  let e := env s (.run w b) x
  let r := x.val
  have at_ : index s (size w) m < r.view.length := Nat.lt_of_lt_of_le (inside s lt) (room x)
  have arg : readArg (e.slots f) j = .ok (index s (size w) m).toUInt64 := e.arg a
  have val : readArg (e.slots f) k = .ok (digit r.x m).toUInt64 := e.arg c
  dsimp only; rw [Bytes.store r.sized at_ (view x f h) arg val r.external,←run_width x]; rfl


private theorem narrowed (x : UInt64) (i : Nat) :
    (IntOp.mk .bits IntDomain.word.rep IntDomain.octet).eval (remaining x i) 0 = some (byte x i).toUInt64 := by
  have id_ : IntDomain.word.rep.canonical (remaining x i) = remaining x i := IntRep.encode_decode64 false _
  simp only [IntOp.eval,id_,←intWord_octet]
  apply congrArg (some ∘ intWord)
  change ((remaining x i).toNat:Int) % 256 = ↑(quotient x i % 256)
  rw [rem_nat];omega

private theorem extended (b : UInt8) :
    (IntOp.mk .bits IntDomain.octet.rep IntDomain.word).eval b.toUInt64 0 = some b.toUInt64 := by
  simp only [IntOp.eval,IntRep.canonical,IntDomain.decode_octet,intWord_octet]
  exact congrArg some (IntRep.encode_decode64 false _)

private def recode (s : Format) (t : Route) (f : Frame) (m dst i : Nat) (src : IntRep) (dom : IntDomain) :
    Option (Adapter.Effect (env s t) (.scalar dst (.integer ⟨.bits,src,dom⟩ (.reg i) (.lit 0))) f m) := do
  if h : src = IntDomain.word.rep ∧ dom = IntDomain.octet then
    match g : f.number? (.reg i) with
    | some (.ref (.rem j)) =>
      return ⟨true,f.set! dst (.object (.atom (some j))),m,fun x => by
        have v : readInteger ((env s t x).slots f) (.reg i) = .ok (remaining x.val.value j) := Env.integer _ g
        simp only [h.1,h.2,runOp,scalarResult,v,Env.put,bind,Except.bind,pure,Except.pure]
        simp [readInteger,pure,Except.pure,narrowed,integerValue,Env.value]
        rfl⟩
    | _ => none
  else if h : src = IntDomain.octet.rep ∧ dom = IntDomain.word then
    match g : f.object? i with
    | some (.atom (some j)) =>
      return ⟨true,f.set! dst (.word (.ref (.digit j))),m,fun x => by
        have v : liveAt ((env s t x).slots f) i = .ok (.octet (byte x.val.value j)) := Env.held _ g
        simp only [h.1,h.2,runOp,scalarResult,readInteger,v,Env.put,bind,Except.bind,pure,Except.pure,extended]
        rfl⟩
    | _ => none
  else none

private def widths : IntDomain := ⟨IntDomain.word.rep,1,8⟩

-- Valid routes carry a literal width. The other two carry an input
-- word whose checked conversion must refuse before any byte access.
private theorem invalidWidth (x : Input t) (bad : t = .zero ∨ t = .large) :
    (IntOp.mk .cast IntDomain.word.rep widths).eval x.val.width 0 = none := by
  have outside : x.val.width.toNat = 0 ∨ x.val.width.toNat > 8 := by
    rcases bad with rfl | rfl
    · exact .inl (path x)
    · exact .inr (path x)
  have rejected : widths.contains (IntDomain.word.rep.decode x.val.width) = false := by
    simp [widths,IntDomain.contains,IntDomain.decode_word] <;> omega
  simp [IntOp.eval,IntFn.checked,rejected]

def primitive (s : Format) (t : Route) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env s t) op f m) :=
  match t,op,m with
  | t,.scalar dst (.integer ⟨.bits,src,dom⟩ (.reg i) (.lit 0)),m => recode s t f m dst i src dom
  | t,.scalar dst (.integer ⟨.cast,src,dom⟩ (.reg i) (.lit 0)),m =>
    if h : src = IntDomain.word.rep ∧ dom = widths ∧
        (t = .zero ∨ t = .large) ∧ f.number? (.reg i) = some (.ref .input) then
      some ⟨false,f,m,fun x => by
        have v : readInteger ((env s t x).slots f) (.reg i) = .ok x.val.width := Env.integer _ h.2.2.2
        simp only [h.1,h.2.1,runOp,scalarResult,v,bind,Except.bind,pure,Except.pure]
        simp [readInteger,pure,Except.pure,invalidWidth x h.2.2.1]⟩
    else none
  | _,.len ..,_ => f.length? (.atom none) .len fun x => ⟨x.val.view.length,rfl,rfl⟩
  | .run w _,.byteLoad dst i j .u8,0 =>
    match a : f.number? j with
    | some (.lit p) => if h : f.object? i=some (.atom none) ∧ p.toNat<size w then
        some ⟨true,f.set! dst (.word (.ref (.octet p.toNat))),0,fun x => load x s f h.1 a h.2⟩ else none
    | _ => none
  | .run w _,.byteStore i j k .u8,m =>
    if h : f.object? i=some (.atom none) ∧ f.number? j=some (.lit (index s (size w) m).toUInt64) ∧
        f.number? k=some (.ref (.digit m)) ∧ m<size w then
      some ⟨true,f,m+1,fun x => store x s f h.1 h.2.1 h.2.2.1 h.2.2.2⟩ else none
  | _,_,_ => none

end Vive.Core.Reference.Library.Endian
