-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! Object payloads wider than max_align_t follow an eight-byte saved
pointer and enough padding to meet the requested alignment. The
metadata is written and restored by copying the pointer representation. -/
namespace Vive.C.Resources.Aligned

abbrev Address := UInt64
abbrev Allocator := UInt64 → Option Address
abbrev Pointers := Address → Option Address

structure Save where
  at_ : Address
  value : Address
  deriving DecidableEq,Repr

structure Block where
  base : Address
  data : Address
  save : Option Save
  deriving DecidableEq,Repr

def Block.install (b : Block) (m : Pointers) : Pointers := fun p =>
  match b.save with | none => m p | some s => if p = s.at_ then some s.value else m p

structure Outcome where
  request : Option UInt64
  result : Option Block
  deriving DecidableEq,Repr

inductive Field where
  | bytes | alignment | pointer | extra
  deriving DecidableEq,Repr

def Field.read (bytes align extra : UInt64) : Field → UInt64
  | .bytes => bytes
  | .alignment => align
  | .pointer => 8
  | .extra => extra

structure Allocate where
  ordinary : Field
  more : Field
  subtract : UInt64
  guardSize : Field
  guardExtra : Field
  count : Field
  extra : Field
  gap : Field
  mask : Field
  low : UInt64
  save : Field
  deriving DecidableEq,Repr

def place (gap mask off : UInt64) (base : Address) : Block :=
  let x := base+gap
  let data := x+((-x) &&& mask)
  ⟨base,data,some ⟨data-off,base⟩⟩

def issue (alloc : Allocator) (size : UInt64) (locate : Address → Block) :=
  Outcome.mk (some size) ((alloc size).map locate)

def simple (base : Address) := Block.mk base base none

def Allocate.run (f : Allocate) (maxAlign bytes align : UInt64) (alloc : Allocator) : Outcome :=
  let read := Field.read bytes align 0
  if align ≤ maxAlign then issue alloc (read f.ordinary) simple
  else
    let extra := 8+read f.more-f.subtract
    let read := Field.read bytes align extra
    if read f.guardSize > 18446744073709551615 - read f.guardExtra then ⟨none,none⟩
    else issue alloc (read f.count+read f.extra) (place (read f.gap) (read f.mask-f.low) (read f.save))

structure Deallocate where
  tested : Field
  before : Field
  deriving DecidableEq,Repr

def Deallocate.run (f : Deallocate) (maxAlign bytes align : UInt64) (m : Pointers) (data : Address) :=
  let read := Field.read bytes align 0
  if read f.tested > maxAlign then m (data-read f.before) else some data

structure Program where
  allocate : Allocate
  deallocate : Deallocate
  deriving DecidableEq,Repr

def expected : Program :=
  ⟨⟨.bytes,.alignment,1,.bytes,.extra,.bytes,.extra,.pointer,.alignment,1,.pointer⟩,⟨.alignment,.pointer⟩⟩

end Vive.C.Resources.Aligned
