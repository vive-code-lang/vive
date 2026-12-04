-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

namespace Vive.Core.Reference.ElementLoan

theorem lent (ran : runOp policy s m (.object (.lend i src count elem)) = .ok out) :
    ∃ value n items, liveAt s src = .ok value ∧ payload count value = .ok (n,items) ∧
      let shape := ObjectShape.array n (count.element elem)
      let data := writeObject shape ⟨Array.replicate shape.layout.size 0⟩ 0 items
      out = ⟨true,s.set! i (some (.byteView ⟨m.regions.size,0,n⟩)),
        {m with regions := m.regions.push data}⟩ := by
  obtain ⟨⟨_,_⟩,loan,done⟩ := Result.bind_ok ran
  obtain ⟨_,held,more⟩ := Result.bind_ok loan
  obtain ⟨⟨_,_⟩,selected,issued⟩ := Result.bind_ok more
  cases issued
  cases done
  exact ⟨_,_,_,held,selected,rfl⟩

private theorem returned (closed : returnOctets s m i src false = .ok (v,after)) :
    liveAt s src = .ok v ∧ s.set! src (some v) = s ∧ after = {m with regions := after.regions, vacantRegions := after.vacantRegions} := by
  obtain ⟨view,_,more⟩ := Result.bind_ok closed
  obtain ⟨val,held,more⟩ := Result.bind_ok more
  have same : s.set! src (some val) = s := by
    unfold liveAt at held
    cases hit : s[src]? <;> simp only [hit,Option.join] at held <;> try contradiction
    rename_i slot
    cases slot <;> cases held
    obtain ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside,←eq]
  simp only [Bool.not_false,↓reduceIte,pure_bind] at more
  split at more
  all_goals
    first | obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more; cases done | cases more
    exact ⟨held,same,rfl⟩

theorem held (closed : returnOctets s m i src false = .ok (v,after)) : liveAt s src = .ok v :=
  (returned closed).1

theorem readonly (closed : returnOctets s m i src false = .ok (v,after)) :
    s.set! src (some v) = s ∧ after = {m with regions := after.regions, vacantRegions := after.vacantRegions} :=
  (returned closed).2

theorem buffer_restored (h : restore (.buffer shape) elem data v = some updated) :
    ∃ cap xs ys, v = .buffer cap xs ∧ readObject (.array xs.size shape) data 0 = some (.record ys) ∧
      updated = .buffer cap ys.toArray := by
  cases v <;> try contradiction
  obtain ⟨item,decoded,done⟩ := Option.bind_eq_some.mp h
  cases item <;> try contradiction
  cases done
  exact ⟨_,_,_,rfl,decoded,rfl⟩

/-- Both returns retire the same region. Only the exclusive loan copies
    the current bytes back to the source. -/
theorem restored (ran : runOp policy s m (.object (.restore src i count elem edit)) = .ok out) :
    ∃ v, returnOctets s m i src false = .ok (v,out.mem) ∧ out.ok ∧
      if edit then ∃ view item, readByteView s i = .ok view ∧
        restore count elem m.regions[view.region]! v = some item ∧
        out.slots = s.set! src (some item)
      else out.slots = s := by
  obtain ⟨⟨_,_⟩,returned,done⟩ := Result.bind_ok ran
  obtain ⟨⟨_,_⟩,closed,next⟩ := Result.bind_ok returned
  cases edit
  · cases next
    cases done
    exact ⟨_,closed,rfl,(readonly closed).1⟩
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at next
    obtain ⟨view,read,decoded⟩ := Result.bind_ok next
    split at decoded <;> try contradiction
    cases decoded
    cases done
    exact ⟨_,closed,rfl,view,_,read,by assumption,rfl⟩

end Vive.Core.Reference.ElementLoan
