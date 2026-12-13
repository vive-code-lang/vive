-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval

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

/-- Only an editable materialized loan can change its source. Returning
    an immutable descriptor leaves the original frame and heap intact. -/
theorem returned (closed : returnOctets s m i src edit = .ok (v,after)) :
    ∃ view, readByteView s i = .ok view ∧ after = view.region.stored?.elim m (reclaimRegion m) ∧
      after = {m with regions := after.regions, vacantRegions := after.vacantRegions} ∧
      ((liveAt s src = .ok v ∧ s.set! src (some v) = s) ∨
        (edit ∧ view.external ∧ ∃ cap xs, liveAt s src = .ok (.buffer cap xs) ∧
          v = .buffer cap (m.regions[view.region]!.data.map Value.octet))) := by
  obtain ⟨view,read,more⟩ := Result.bind_ok closed
  obtain ⟨val,held,more⟩ := Result.bind_ok more
  have same : s.set! src (some val) = s := by
    unfold liveAt at held
    cases hit : s[src]? <;> simp only [hit,Option.join] at held <;> try contradiction
    rename_i slot
    cases slot <;> cases held
    obtain ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside,←eq]
  refine ⟨view,read,?_⟩
  cases edit <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at more
  case' true =>
    cases val <;> try contradiction
    simp only [pure_bind] at more
  all_goals
    cases key : view.region.stored? with
    | none =>
      simp only [key] at more
      cases more
      exact ⟨by simp [key],rfl,.inl ⟨held,same⟩⟩
    | some region =>
      have external : view.external := by simp [ByteView.external,key]
      simp only [key] at more
      cases more
      refine ⟨by simp [key],rfl,?_⟩
      first | exact .inl ⟨held,same⟩ | exact .inr ⟨rfl,external,_,_,held,rfl⟩

theorem held (closed : returnOctets s m i src false = .ok (v,after)) : liveAt s src = .ok v := by
  obtain ⟨_,_,_,_,unchanged | ⟨edit,_⟩⟩ := returned closed
  · exact unchanged.1
  · contradiction

theorem readonly (closed : returnOctets s m i src false = .ok (v,after)) :
    s.set! src (some v) = s ∧ after = {m with regions := after.regions, vacantRegions := after.vacantRegions} := by
  obtain ⟨_,_,_,heap,unchanged | ⟨edit,_⟩⟩ := returned closed
  · exact ⟨unchanged.2,heap⟩
  · contradiction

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
        (if view.external then restore count elem m.regions[view.region]! v = some item else item = v) ∧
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
    by_cases external : view.external
    rotate_left
    · simp [external] at decoded
      cases decoded; cases done
      exact ⟨_,closed,rfl,view,_,read,by simp [external],rfl⟩
    simp only [external,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at decoded
    split at decoded <;> try contradiction
    cases decoded
    cases done
    exact ⟨_,closed,rfl,view,_,read,by simp only [external,↓reduceIte]; assumption,rfl⟩

/-- Neither form of restoration can change storage through a descriptor
    which carries its own immutable bytes. -/
theorem immutable_restore (returns : op.restore? = some (i,src))
    (read : readByteView s i = .ok view) (immutable : ¬view.external)
    (ran : runOp policy s m op = .ok out) : out = ⟨true,s,m⟩ := by
  have kept {edit v n} (raw : returnOctets s m i src edit = .ok (v,n)) :
      s.set! src (some v) = s ∧ n = m := by
    obtain ⟨_,r,mem,_,same⟩ := returned raw
    cases Except.ok.inj (read.symm.trans r)
    have none_ : view.region.stored? = none := by simpa [ByteView.external] using immutable
    exact ⟨(same.resolve_right (fun mod => immutable mod.2.1)).2, by simpa [none_] using mem⟩
  cases op <;> try contradiction
  case returnOctets =>
    cases returns
    obtain ⟨⟨_,_⟩,closed,done⟩ := Result.bind_ok ran
    cases done
    simp only [(kept closed).1,(kept closed).2]
  case object action =>
    cases action <;> try contradiction
    case restore root loan count elem edit =>
      cases returns
      obtain ⟨_,closed,pass,update⟩ := restored ran
      obtain ⟨slots,mem⟩ := kept closed
      have same : out.slots = s := by
        cases edit
        · exact update
        obtain ⟨_,_,eq,result,frame⟩ := update
        cases Except.ok.inj (read.symm.trans eq)
        rw [if_neg immutable] at result
        rw [frame,result,slots]
      cases out
      simp_all

end Vive.Core.Reference.ElementLoan
