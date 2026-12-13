-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.Library.Body

/-! A guard, one byte store, an increment and a back edge. Recognition
    uses the instruction targets in the prepared worker. Both bounds
    and values can come from registers. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference
open Library.Bytes (sized write)

/-- A physical loop may use its counter directly. A source range
    can first deliver the counter into a distinct lexical index. -/
structure Index (q : CheckedProc) (cursor body : Nat) where
  item : Nat
  atStore : Nat
  step : (item = cursor ∧ atStore = body) ∨
    ∃ no, q.code[body]? = some (.step (.set item (.reg cursor)) atStore no)

private def index (q : CheckedProc) (cursor body : Nat) : Option (Index q cursor body) :=
  match h : q.code[body]? with
  | some (.step (.set item (.reg from_)) dst no) =>
    if eq : from_ = cursor then some ⟨item,dst,.inr ⟨no,by rwa [eq] at h⟩⟩ else none
  | _ => some ⟨cursor,body,.inl ⟨rfl,rfl⟩⟩

abbrev Stable (dst : Nat) (bound value : Arg) (i : Nat) :=
  i ≠ dst ∧ bound ≠ .reg i ∧ value ≠ .reg i

structure Loop (q : CheckedProc) (header : Nat) where
  cursor : Nat
  bound : Arg
  dst : Nat
  value : Arg
  body : Nat
  finish : Nat
  bump : Nat
  failed : Nat
  latch : Nat
  denied : Nat
  binding : Index q cursor body
  sourceIndex : Nat
  forwarded : sourceIndex = binding.item ∨ sourceIndex = cursor
  stable : Stable dst bound value cursor
  preserved : Stable dst bound value binding.item
  guard : q.code[header]? = some (.step (.cmp .lt (.reg cursor) bound) body finish)
  store : q.code[binding.atStore]? = some (.step (.byteStore dst (.reg sourceIndex) value .u8) bump failed)
  next : q.code[bump]? = some (.step (.bin .add cursor (.reg cursor) (.lit 1)) latch denied)
  back : q.code[latch]? = some (.jump header)

private def get (q : CheckedProc) (pc : Nat) : Option {ins // q.code[pc]? = some ins} :=
  match q.code[pc]? with
  | none => none
  | some i => some ⟨i,rfl⟩

def find? (q : CheckedProc) (pc : Nat) : Option (Loop q pc) := do
  let ⟨.step (.cmp .lt (.reg i) bound) body finish,guard⟩ ← get q pc | none
  let binding ← index q i body
  let ⟨.step (.byteStore dst (.reg j) value .u8) bump failed,store⟩ ← get q binding.atStore | none
  let ⟨.step (.bin .add pos (.reg cur) (.lit stride)) latch denied,next⟩ ← get q bump | none
  let ⟨.jump top,back⟩ ← get q latch | none
  if same : (j = binding.item ∨ j = i) ∧ pos = i ∧ cur = i ∧ stride = 1 ∧ top = pc then
    if valid : Stable dst bound value i ∧ Stable dst bound value binding.item then
      return ⟨i,bound,dst,value,body,finish,bump,failed,latch,denied,binding,j,same.1,valid.1,valid.2,guard,
        store, by rwa [same.2.1,same.2.2.1,same.2.2.2.1] at next, by rwa [same.2.2.2.2] at back⟩
  none

structure Operands (loop : Loop q head) (view : ByteView) (value : UInt8) (limit i : Nat) (s : Slots) : Prop where
  source : readByteView s loop.dst = .ok view
  byte : readArg s loop.value = .ok value.toUInt64
  bound : readArg s loop.bound = .ok limit.toUInt64
  index : readArg s (.reg loop.cursor) = .ok i.toUInt64
  fits : sized view
  covers : limit ≤ view.length
  inside : i ≤ limit
  external : view.external
  fitsItem : loop.binding.item < s.size

variable {q : CheckedProc} {head : Nat} {loop : Loop q head}

def incremented (loop : Loop q head) (s : Slots) (i : Nat) :=
  s.set! loop.cursor (some (.word (i+1).toUInt64))

private theorem unaffected {x : Arg} {i : Nat} (distinct : x ≠ .reg i) :
    readArg (s.set! i v) x = readArg s x := by
  cases x with
  | lit => rfl
  | reg src =>
    have ne : i ≠ src := fun eq => distinct (by rw [eq])
    simp [readArg,liveAt,Array.set!_eq_setIfInBounds,ne]

theorem Operands.wordBound (h : Operands loop v b n i slots) : n < UInt64.size :=
  Nat.lt_of_le_of_lt h.covers h.fits

theorem Operands.follows (h : Operands loop v b n i slots) (hit : i < n) :
    Operands loop v b n (i+1) (incremented loop slots i) := by
  have live : loop.cursor < slots.size := by
    by_cases ok : loop.cursor < slots.size
    · exact ok
    · have known := h.index
      simp [readArg,liveAt,getElem?_neg slots loop.cursor ok,bind,Except.bind] at known
  refine ⟨?_,?_,?_,?_,h.fits,h.covers,hit,h.external,?_⟩
  · simpa [incremented,readByteView,liveAt,Array.set!_eq_setIfInBounds,loop.stable.1] using h.source
  · simpa only [incremented,unaffected loop.stable.2.2] using h.byte
  · simpa only [incremented,unaffected loop.stable.2.1] using h.bound
  · simp [incremented,readArg,liveAt,Array.set!_eq_setIfInBounds,live,bind,Except.bind,pure,Except.pure]
  · simpa [incremented,Array.set!_eq_setIfInBounds] using h.fitsItem

def delivered (loop : Loop q head) (s : Slots) (i : Nat) :=
  s.set! loop.binding.item (some (.word i.toUInt64))

abbrev Bound (loop : Loop q head) (s : Slots) (i : Nat) :=
  readArg s (.reg loop.binding.item) = .ok i.toUInt64

theorem Operands.received (h : Operands loop v b n i slots) :
    Operands loop v b n i (delivered loop slots i) ∧ Bound loop (delivered loop slots i) i := by
  have hit : Bound loop (delivered loop slots i) i := by
    simp [Bound,delivered,readArg,liveAt,Array.set!_eq_setIfInBounds,h.fitsItem,bind,Except.bind,pure,Except.pure]
  refine ⟨⟨?_,?_,?_,?_,h.fits,h.covers,h.inside,h.external,?_⟩,hit⟩
  · simpa [delivered,readByteView,liveAt,Array.set!_eq_setIfInBounds,loop.preserved.1] using h.source
  · simpa only [delivered,unaffected loop.preserved.2.2] using h.byte
  · simpa only [delivered,unaffected loop.preserved.2.1] using h.bound
  · by_cases eq : loop.cursor = loop.binding.item
    · simpa only [eq] using hit
    · have distinct : (.reg loop.cursor : Arg) ≠ .reg loop.binding.item := by simpa using eq
      simpa only [delivered,unaffected distinct] using h.index
  · simpa [delivered,Array.set!_eq_setIfInBounds] using h.fitsItem

theorem Operands.copy (h : Operands loop v b n i s) :
    runOp policy s m (.set loop.binding.item (.reg loop.cursor)) = .ok ⟨true,delivered loop s i,m⟩ := by
  simp only [runOp,h.index,delivered]
  rfl

theorem Operands.check (h : Operands loop v b n i s) :
    runOp policy s m (.cmp .lt (.reg loop.cursor) loop.bound) = .ok ⟨decide (i < n),s,m⟩ := by
  have ok := Library.cmp_lt (Nat.lt_of_le_of_lt h.inside h.wordBound) h.wordBound
  simp [runOp,h.index,h.bound,ok,bind,Except.bind,pure,Except.pure]

/-- Copy propagation can forward the counter into the store. -/
theorem Operands.storedIndex (h : Operands loop v b n i s) (held : Bound loop s i) :
    readArg s (.reg loop.sourceIndex) = .ok i.toUInt64 := by
  rcases loop.forwarded with eq | eq <;> rw [eq]
  · exact held
  · exact h.index

theorem Operands.store (h : Operands loop v b n i s) (room : i < n) (held : Bound loop s i) :
    runOp policy s m (.byteStore loop.dst (.reg loop.sourceIndex) loop.value .u8) = .ok ⟨true,s,write m v i b⟩ :=
  Library.Bytes.store h.fits (Nat.lt_of_lt_of_le room h.covers) h.source (h.storedIndex held) h.byte h.external

theorem Operands.inc (h : Operands loop v b n i s) :
    runOp policy s m (.bin .add loop.cursor (.reg loop.cursor) (.lit 1)) = .ok ⟨true,incremented loop s i,m⟩ := by
  have eq : (i+1).toUInt64 = IR.Bin.add.eval i.toUInt64 1 := by simp [IR.Bin.eval]
  simp only [runOp,h.index,incremented,eq]
  rfl

end ViveProofs.Traversal.Stores
