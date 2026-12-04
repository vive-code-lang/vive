-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Parser
import Vive.C.Resources.Aligned.Bounds

/-! Every successful object allocation has one original pointer.
Its deallocator recovers that pointer via the header slot or
passes the ordinary allocation through directly. -/
namespace Vive.C.Resources.Aligned

def allocate (header : String) (maxAlign bytes a : UInt64) (alloc : Allocator) :=
  (parse header).map (fun p => p.allocate.run maxAlign bytes a alloc)

def deallocate (header : String) (maxAlign bytes a : UInt64) (m : Pointers) (data : Address) :=
  (parse header).bind (fun p => p.deallocate.run maxAlign bytes a m data)

def Block.Saved (b : Block) (m : Pointers) := ∀ s, b.save = some s → m s.at_ = some s.value

theorem Block.written (b : Block) (m : Pointers) : b.Saved (b.install m) := by
  intro s eq
  simp [install,eq]

theorem acquire (rt : checked header) (ok : Alignment a) :
    allocate header maxAlign bytes a alloc = some (plan maxAlign bytes a alloc) := by
  simp [allocate,parsed rt,allocation ok]

theorem restore (saved : (locate maxAlign a base).Saved m) :
    expected.deallocate.run maxAlign bytes a m (locate maxAlign a base).data = some base := by
  unfold Deallocate.run expected Field.read
  by_cases small : a ≤ maxAlign
  · simp [locate,small,simple,UInt64.not_lt.mpr small]
  · have large := UInt64.not_le.mp small
    have eq := saved ⟨(padded a base).data-8,base⟩ (by simp [locate,small,padded,place])
    simpa [locate,small,large] using eq

theorem original (rt : checked header) (ok : Alignment a) (request : allocate header maxAlign bytes a alloc = some out)
    (got : out.result = some b) (saved : b.Saved m) :
    ∃ n, out.request = some n ∧ n.toNat = size maxAlign bytes a ∧ alloc n = some b.base ∧
      deallocate header maxAlign bytes a m b.data = some b.base := by
  rw [acquire rt ok] at request
  cases Option.some.inj request
  obtain ⟨fit,base,hook,rfl⟩ := granted got
  have old : (locate maxAlign a base).base = base := by unfold locate; split <;> rfl
  let n := (size maxAlign bytes a).toUInt64
  refine ⟨n,?_,Nat.mod_eq_of_lt fit,old.symm ▸ hook,?_⟩
  · simp only [plan,if_pos fit,issue]; rfl
  · simp only [deallocate,parsed rt,Option.bind,old]
    exact restore saved

end Vive.C.Resources.Aligned
