-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Receipts.Append
import Vive.C.Service.Runtime.Receipts.Parser

/-!
# Keeping unlinked nodes until their mutex acquisition

A successful allocator produces a fresh address. Each pending
node retains its payload and null successor while peers allocate
or append their own nodes.
-/
namespace Vive.C.Service.Runtime.Receipts

namespace Ready
variable {s : Store α} {x y : Node α}

theorem other (ok : Ready s items x) (fresh_ : s.pool.fresh y.address) : Ready (s.new y) items x := by
  have ne : x.address ≠ y.address := by
    intro eq
    have prior := ok.payload
    rw [eq,fresh_] at prior
    cases prior
  refine ⟨?_,?_,ok.outside,ok.fresh⟩
  · simpa [Store.new,Pool.allocate,ne] using ok.payload
  · simpa [Store.new,Pool.allocate,ne] using ok.null

theorem kept (ok : Ready s items x) (ne : x.address ≠ y.address) :
    Ready ((s.attach y.address).move y.address) (items ++ [y]) x := by
  refine ⟨ok.payload,?_,?_,?_⟩
  · simpa [Store.move,Store.attach,Pool.set,ok.outside] using ok.null
  · simpa [Store.move] using ne
  · simp [ok.fresh,ne]

end Ready

inductive Lock where
  | free
  | held (address : Nat)
  | linked (address : Nat)
  | written (address : Nat)

abbrev Waiters := Nat → Option Tag

structure Machine where
  log : Store Tag
  pending : Waiters
  lock : Lock

def Machine.place (m : Machine) (k : Kernel) (address : Nat) (tag : Tag) :=
  {m with log := m.log.new ⟨address,k.tag tag⟩,pending := fun i => if i = address then some tag else m.pending i}

def Machine.view (m : Machine) :=
  match m.lock with
  | .linked i => m.log.move i
  | _ => m.log

theorem Machine.new_view (m : Machine) (k i tag) :
    (m.place k i tag).view = m.view.new ⟨i,k.tag tag⟩ := by
  rcases m with ⟨s,w,l⟩
  cases l <;> rfl

theorem Machine.memory (m : Machine) : m.view.pool = m.log.pool := by
  rcases m with ⟨s,w,l⟩
  cases l <;> rfl

def Retained (s : Store Tag) (pending : Waiters) (xs : List (Node Tag)) :=
  ∀ i v, pending i = some v → Ready s xs ⟨i,v⟩

structure Valid (m : Machine) (xs : List (Node Tag)) : Prop where
  writes : Rep m.view xs
  pending : Retained m.view m.pending xs

theorem Valid.placed (c : Certificate src) (ok : Valid m xs) (fresh : m.log.pool.fresh i) (v : Tag) :
    Valid (m.place c.code i v) xs := by
  rw [←m.memory] at fresh
  obtain ⟨old,prepared⟩ := ok.writes.prepared (x := ⟨i,v⟩) fresh
  constructor <;> rw [Machine.new_view,c.tag]
  · exact old
  · intro j tag seen
    simp only [Machine.place] at seen
    split at seen
    · rename_i eq
      subst j
      cases seen
      exact prepared
    · exact (ok.pending _ _ seen).other fresh

end Vive.C.Service.Runtime.Receipts
