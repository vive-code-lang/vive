-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Requests
import Vive.C.Sync.Shared.Operands
import Vive.C.Sync.Shared.Admissible
import Vive.C.Resources.Growth.Cycle

/-! The physical state of a word transferred through a shared cell. Each singleton allocation has one possibly uninitialized word. Popping shortens the descriptor and reads its initialized word; the bytes remain until overwritten or freed. The shared provider holds a descriptor, so copying the descriptor preserves the identity of the underlying word. Its raw memory-order and mutex events are retained. -/
namespace Vive.C.Sync.Lock

abbrev Buf := Buffer UInt64
abbrev Cells (α : Type := UInt64) := UInt64 → Option (Option α)

structure Heap (α : Type := UInt64) where
  cells : Cells α
  shared : Shared.Heap Buf

def Heap.write (h : Heap α) (p : UInt64) (v : Option (Option α)) :=
  {h with cells := fun i => if p = i then v else h.cells i}

def Heap.exchange (h : Heap α) (p : UInt64) (v : Option (Shared.Cell Buf)) :=
  {h with shared := Shared.put h.shared p v}

structure Choices where
  data : Option UInt64
  source : Shared.External

def Choices.alloc (e : Choices) : Resources.Growth.Reallocator := fun _ _ => e.data.map UInt64.toNat

structure Library (header text : String) where
  growth : Resources.Growth.checked header
  retire : Resources.Header.Checked header
  shared : Shared.Checked text

def install (header text : String) : Option (Library header text) := do
  let f ← Resources.Header.inspect? header
  if ok : Resources.Growth.checked header ∧ Shared.Checked text then return ⟨ok.1,f,ok.2⟩
  none

inductive Effect (α : Type := UInt64)
  | reserve (alloc : Resources.Growth.Request)
  | free (allocation : Resources.Allocation)
  | write (key : UInt64) (value : α)
  | read (key : UInt64) (value : α)
  | shared (operation : Shared.Request Buf) (effects : List (Shared.Event Buf))

structure Response (α : Type := UInt64) where
  reply : Reply UInt64 α
  heap : Heap α
  effects : List (Effect α)

def create (header : String) (h : Heap α) (e : Choices) (bytes : UInt64 := 8) : Option (Response α) := do
  let a ← Resources.Growth.init header e.alloc 1 bytes
  let effects : List (Effect α) := a.request.toList.map Effect.reserve
  let some store := a.published | return ⟨.refused,h,effects⟩
  let buf := Buffer.ofStorage store
  guard (buf.data != 0 && (h.cells buf.data).isNone)
  return ⟨.buffer buf,h.write buf.data (some none),effects⟩

def push (h : Heap α) (b : Buf) (v : α) : Option (Response α) := do
  if !(decide (b.len < b.cap)) then return ⟨.refused,h,[]⟩
  guard (b.len == 0 && b.cap == 1 && (h.cells b.data).isSome)
  return ⟨.buffer {b with len := b.len+1},h.write b.data (some (some v)),[.write b.data v]⟩

def take (h : Heap α) (b : Buf) : Option (Response α) := do
  if b.len == 0 then return ⟨.refused,h,[]⟩
  guard (b.len == 1 && b.cap == 1)
  let n ← (h.cells b.data).join
  return ⟨.item {b with len := b.len-1} n,h,[.read b.data n]⟩

def release (header : String) (h : Heap α) (b : Buf) : Option (Response α) := do
  if b.len != 0 then return ⟨.refused,h,[]⟩
  let rt ← Resources.Header.read header
  let (cleared,receipt) ← rt.link b.storage
  let key := (← receipt.pointer).toUInt64
  guard (receipt.capacity == 1 && (h.cells key).isSome)
  return ⟨.buffer (Buffer.ofStorage cleared),h.write key none,[.free receipt]⟩

def reply : Shared.Reply Buf → Option (Reply UInt64 α)
  | .waiting => none
  | .refused => some .refused
  | .ack => some .ack
  | .id k => some (.id k)
  | .value b => some (.buffer b)

def provider (text : String) (h : Heap α) (q : Shared.Request Buf) : Option (Response α) := do
  guard (Shared.allowed h.shared q)
  let z ← Shared.run text h.shared q
  return ⟨←reply z.reply,{h with shared := z.heap},[.shared q z.events]⟩

def run (header text : String) (h : Heap α) (e : Choices) (r : Request UInt64 α) (bytes : UInt64 := 8) : Option (Response α) := match r with
  | .init => create header h e bytes
  | .put b v => push h b v
  | .take b => take h b
  | .free b => release header h b
  | .create b => provider text h (.create b e.source.key e.source.initialized)
  | .retain k => provider text h (.retain k)
  | .release k => provider text h (.release k)
  | .lock k w => provider text h (.lock k e.source.actor w e.source.denied)
  | .unlock k b => provider text h (.unlock k e.source.actor b)
  | .close k => provider text h (.close k e.source.observed)

def Served (header text : String) (e : Choices) (h : Heap α) (r : Event UInt64 α) (k : Heap α) (bytes : UInt64 := 8) :=
  ∃ effects, run header text h e r.request bytes = some ⟨r.reply,k,effects⟩

end Vive.C.Sync.Lock
