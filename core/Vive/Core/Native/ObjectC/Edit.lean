-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Lens

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (Inputs View)
variable {env : Inputs Value} {m : Memory} {v child : View} {i j : UInt64}
variable {r : Resolution records outer elem pr s route}

theorem stored_extent {id j : Nat} (has : id < m.regions.size) :
    (rewritten t m q j item).regions[id]!.size = m.regions[id]!.size :=
  rewritten_extent (k:=.stored id) has

theorem Resident.edited (live : Resident m v width) : Resident (rewritten t m q k item) v width :=
  ⟨rewritten_valid live.valid,by rw [stored_extent (show v.region < m.regions.size from live.valid.1)]; exact live.extent⟩

def Saved (c : Certificate e (.write a idx src s) y n text) (env : Inputs Value) (m after_ : Memory) :=
  c.run env m = some ⟨true,y,none,after_.regions⟩

theorem Lens.saved (k : Lens r m v i root child) (c : Certificate e (.write a idx src s) y n text)
    (access : Addressed e env a idx child j) (hit : j.toNat < pr.count) (value : Supplied e env src s x) :
    Saved c env m (rewritten s m (logical child) j.toNat x) :=
  c.stored access k.resident (k.hit hit) value

/-- An actual C member store updates the enclosing logical value.
    The member descriptor still addresses the same logical path,
    and every read via a divergent path retains its former result. -/
theorem Lens.write (k : Lens r m v i root child) (c : Certificate e (.write a idx src s) y n text)
    (access : Addressed e env a idx child j) (hit : j.toNat < pr.count) (source : Supplied e env src s x)
    (value : Representable s x) :
    ∃ next, replace root (route.indices j.toNat) x = some next ∧
      (∀ other, siblings (route.indices j.toNat) other → readFields next other = readFields root other) ∧
      let after_ := rewritten pr.parent m (logical v) i.toNat next
      Saved c env m after_ ∧ Lens r after_ v i next child := by
  obtain ⟨next,edit,same,focus⟩ := k.value.replaced hit rfl value
  have ran := k.saved c access hit source
  rw [k.address,same] at ran
  have region : v.region < m.regions.size := k.value.region.1
  exact ⟨next,edit,fun _ more => replace_other edit more,ran,focus,by rw [stored_extent region]; exact k.extent,k.address⟩

/-- Two emitted statements using the same descriptor and index
    perform a logical write followed by a read of the supplied value. -/
theorem Lens.reused (k : Lens r m v i root child)
    (set_ : Certificate e (.write a idx src s) y n first) (put : Addressed e env a idx child j)
    (value : Supplied e env src s x) (ok : Representable s x) (hit : j.toNat < pr.count)
    (get : Certificate w (.read d b arg s) yes no second) (arg_ : Addressed w env' b arg child j) :
    ∃ after_, Saved set_ env m after_ ∧ Returns get env' after_ x := by
  obtain ⟨next,edited,_,ran,kept⟩ := k.write set_ put hit value ok
  exact ⟨_,ran,(kept.reader get arg_).mpr ⟨hit,replace_get edited⟩⟩

/-- A nested projection takes its root value from the first field
    lookup, at the selected array ordinal, through the actual C
    descriptor returned by the enclosing projection. -/
theorem Lens.nested (k : Lens r m v i root child)
    (c : Certificate e (.project d a idx pr') y n text) (arg_ : Addressed e env a idx child j)
    (typed : ((types e).ty d).isTypedView) (same : pr'.parent = s) (hit : j.toNat < pr.count) :
    ∃ item, readFields root (route.indices j.toNat) = .ok item ∧ Projects c env m child j item := by
  obtain ⟨item,get,cell⟩ := k.value.element hit
  refine ⟨item,get,(c.projected typed arg_ (same.symm ▸ k.resident)).mpr ?_⟩
  rwa [k.address,same]

end Vive.Core.Native.ObjectC
