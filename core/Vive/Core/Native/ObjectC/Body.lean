-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Copy
import Vive.Core.Reference.ObjectCodec.Parts
import Vive.Core.Reference.ObjectCodec.Schema

namespace Vive.Core.Native.ObjectC
open Vive.C.Objects Reference.ObjectCodec

def restrictions (d : IntDomain) :=
  (if d.lo = d.rep.lower then [] else [Test.minimum d.rep d.lo]) ++
  (if d.hi = d.rep.upper then [] else [Test.maximum d.rep d.hi])

/-- Domain checks on by-value integer parameters precede the public call. -/
def inputBounds (q : Proc) : List (Nat × Test) :=
  q.args.zipIdx.flatMap fun (s,i) =>
    if s.live then (s.ty.intDomain?.toList.flatMap restrictions).map (i,·) else []

def tests : Ty → List Test
  | .boolean => [.flag]
  | .integer d => restrictions d.storage
  | _ => []

def scalar (t : Ty) : Atom := ⟨t,(ObjectShape.scalar t).layout.size,tests t⟩

/-- A candidate C access program for the declared shape. Its byte
    displacements, loop limits, strides, and comparison constants are
    operands of the C statements. -/
def block : ObjectShape → Body
  | .scalar t => .scalar (scalar t)
  | .array n e => .loop n e.layout.size (block e)
  | .product a fs =>
      .fields (fs.attach.zipWith (fun x off => (block x.val,off)) (ObjectShape.product a fs).layout.offsets)
termination_by s => sizeOf s
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem x.property
    simp; omega

theorem children (s : ObjectShape) : (block s).children = (parts s).map (Prod.map block id) := by
  cases s with
  | scalar => rw [block]; rfl
  | array => rw [block, Body.children, parts, List.map_map]; rfl
  | product =>
    rw [block, Body.children, parts, ← List.zip_map_left, ← List.zipWith_map_left (g := Prod.mk), ← List.zip_eq_zipWith]
    simp

def schedule (s : ObjectShape) (base : Nat) := (block s).accesses base

theorem single (t : Ty) (base : Nat) : schedule (.scalar t) base = [⟨scalar t,base⟩] := by
  rw [schedule, block, Body.accesses]

theorem combine (agg : composite s) :
    schedule s base = (parts s).flatMap fun p => schedule p.1 (base+p.2) := by
  have many : (block s).many := by
    cases s <;> try contradiction
    all_goals rw [block]; rfl
  unfold schedule
  rw [Body.expand many, children, List.flatMap_map]
  rfl

theorem nested (agg : composite s) :
    a ∈ schedule s base ↔ ∃ c k, (c,k) ∈ parts s ∧ a ∈ schedule c (base+k) := by
  rw [combine agg, List.mem_flatMap]
  constructor
  · rintro ⟨⟨c,k⟩,h,v⟩
    exact ⟨c,k,h,v⟩
  · rintro ⟨c,k,h,v⟩
    exact ⟨(c,k),h,v⟩

end Vive.Core.Native.ObjectC
