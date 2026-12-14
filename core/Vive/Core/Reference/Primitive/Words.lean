-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.ReferenceFacts
import Vive.Core.Result.Bind

/-! Word operations and byte windows use the same operands and results
    in the frame and worker proofs. -/
namespace Vive.Core.Reference
open scoped Vive.Core.Result

def WordInputs (word : Arg → Prop) : Op → Prop
  | .set _ a | .countZeros _ _ a => word a
  | .lookup i _ => word (.reg i)
  | .bin _ _ a b | .cmp _ a b | .divmod _ _ a b => word a ∧ word b
  | .boolEq a b => word (.reg a) ∧ word (.reg b)
  | .select _ _ a b x y => word a ∧ word b ∧ word x ∧ word y
  | _ => False

@[inline] instance (word op) [DecidablePred word] : Decidable (WordInputs word op) := by
  cases op <;> unfold WordInputs <;> infer_instance

@[inline] def WordInputs.writes (put : α → Nat → α) (a : α) : Op → α
  | .set d .. | .bin _ d .. | .select _ d .. | .countZeros _ d .. | .lookup d .. => put a d
  | .divmod q r .. => put (put a q) r
  | _ => a

/-- A successful calculation writes only word results. Refusal keeps
    the input slots. Both outcomes preserve memory. -/
theorem WordInputs.run {holds : α → Slots → Prop} (rule : WordInputs word op)
    (read : ∀ {x}, word x → ∃ v, readArg s x = .ok v) (seen : holds a s)
    (store : ∀ {a s}, holds a s → ∀ i x, holds (put a i) (s.set! i (some (.word x)))) :
    (∃ t, runOp policy s m op = .ok ⟨true,t,m⟩ ∧ holds (writes put a op) t) ∨
    runOp policy s m op = .ok ⟨false,s,m⟩ := by
  cases op <;> try contradiction
  case set | countZeros =>
    obtain ⟨_,v⟩ := read rule
    exact .inl ⟨_,by simp [runOp,v] <;> rfl,store seen _ _⟩
  case lookup i table =>
    obtain ⟨n,index⟩ := read rule
    cases hit : table.words[n.toNat]? with
    | none => exact .inr (by simp [runOp,index,hit])
    | some x => exact .inl ⟨_,by simp [runOp,index,hit] <;> rfl,store seen _ x⟩
  case select f _ _ _ x y =>
    obtain ⟨u,l⟩ := read rule.1
    obtain ⟨v,r⟩ := read rule.2.1
    obtain ⟨_,w⟩ := read (x := if f.eval u v then x else y) (by split <;> first | exact rule.2.2.1 | exact rule.2.2.2)
    exact .inl ⟨_,by simp [runOp,l,r,w] <;> rfl,store seen _ _⟩
  all_goals
    obtain ⟨u,l⟩ := read rule.1
    obtain ⟨v,r⟩ := read rule.2
    simp only [runOp,l,r,Result.ok_bind,Result.pure_ok,writes]
  case bin => exact .inl ⟨_,rfl,store seen _ _⟩
  case divmod =>
    split
    · exact .inr rfl
    exact .inl ⟨_,rfl,store (store seen _ _) _ _⟩
  case cmp f _ _ => cases f.eval u v <;> first | exact .inr rfl | exact .inl ⟨_,rfl,seen⟩
  case boolEq => cases u == v <;> first | exact .inr rfl | exact .inl ⟨_,rfl,seen⟩

def WindowOperands (word : Arg → Prop) (w : WindowBorrow Nat Arg) :=
  word w.start ∧ word w.count ∧ match w.series? with
    | none => True
    | some s => word s.pitch ∧ word s.rows ∧ word s.index

@[inline] instance (word w) [DecidablePred word] : Decidable (WindowOperands word w) := by
  unfold WindowOperands; cases w.series? <;> infer_instance

theorem WindowOperands.run (ok : WindowOperands word w)
    (get : ∀ {x}, word x → ∃ v, readArg s x = .ok v) (view : readByteView s w.source = .ok v) :
    ∃ out, runOp policy s m (.openWindow w) = .ok out := by
  obtain ⟨dst,src,first,width,series⟩ := w
  obtain ⟨_,a⟩ := get ok.1
  obtain ⟨n,b⟩ := get ok.2.1
  have start : ∃ off, readWindowStart s first v.length.toUInt64 n series = .ok off := by
    cases series with
    | none => simp [readWindowStart,a]
    | some series =>
      obtain ⟨_,p⟩ := get ok.2.2.1
      obtain ⟨_,r⟩ := get ok.2.2.2.1
      obtain ⟨_,i⟩ := get ok.2.2.2.2
      simp [readWindowStart,a,p,r,i]
  obtain ⟨off,ready⟩ := start
  simp only [runOp,view,b,ready,Result.ok_bind]
  split <;> exact ⟨_,rfl⟩

/-- A selected row is contained in the input. On refusal the
    incoming frame survives unchanged. Neither outcome writes memory. -/
theorem window_outcome (ran : runOp policy s m (.openWindow w) = .ok out) :
    out = ⟨false,s,m⟩ ∨ ∃ parent child, readByteView s w.source = .ok parent ∧
      ByteOrigin.Within parent child ∧ out = ⟨true,s.set! w.dst (some (.byteView child)),m⟩ := by
  obtain ⟨dst,src,first,n,series⟩ := w
  obtain ⟨_,read,next⟩ := Result.bind_ok ran
  obtain ⟨_,_,more⟩ := Result.bind_ok next
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  split at done <;> cases done
  · rename_i child narrowed
    obtain ⟨_,_,cut⟩ := Option.bind_eq_some.mp narrowed
    exact .inr ⟨_,_,read,ByteView.window_within cut,rfl⟩
  · exact .inl rfl

end Vive.Core.Reference
