-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval

namespace Vive.Core.Reference.ElementLoan

theorem lent (ran : runOp policy s m (.lend i src count elem) = .ok out) :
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

/-- Retiring a materialized loan closes only its own region. -/
structure Closed (s : Slots) (m : Memory) (i src : Nat) (v : Value) (n : Memory) : Prop where
  held : liveAt s src = .ok v
  retired : ∃ view, readByteView s i = .ok view ∧ n = view.region.stored?.elim m (reclaimRegion m)

theorem Closed.slots (closed : Closed s m i src v n) : s.set! src (some v) = s := by
  have held := closed.held
  unfold liveAt at held
  cases hit : s[src]? <;> simp only [hit,Option.join] at held <;> try contradiction
  rename_i slot
  cases slot <;> cases held
  obtain ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside,←eq]

theorem Closed.frame (closed : Closed s m i src v n) :
    n = {m with regions := n.regions,vacantRegions := n.vacantRegions} := by
  obtain ⟨view,_,rfl⟩ := closed.retired
  cases view.region.stored? <;> rfl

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
theorem restored (ran : runOp policy s m (.restore src i count elem edit) = .ok out) :
    ∃ v, Closed s m i src v out.mem ∧ out.ok ∧
      if edit then ∃ view item, readByteView s i = .ok view ∧
        (if view.external then restore count elem m.regions[view.region]! v = some item else item = v) ∧
        out.slots = s.set! src (some item)
      else out.slots = s := by
  obtain ⟨⟨_,_⟩,raw,done⟩ := Result.bind_ok ran
  obtain ⟨view,read,more⟩ := Result.bind_ok raw
  obtain ⟨v,held,more⟩ := Result.bind_ok more
  have closed : Closed s m i src v (view.region.stored?.elim m (reclaimRegion m)) := ⟨held,view,read,rfl⟩
  cases key : view.region with
  | immutable data =>
    simp only [key] at more
    cases more; cases done
    rw [key] at closed
    refine ⟨_,closed,rfl,?_⟩
    cases edit
    · exact closed.slots
    · exact ⟨view,_,read,by simp [ByteView.external,key,ByteRegion.stored?],rfl⟩
  | stored r =>
    rw [key] at closed
    cases edit <;> simp only [key,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at more
    · cases more; cases done
      exact ⟨_,closed,rfl,closed.slots⟩
    split at more <;> try contradiction
    cases more; cases done
    exact ⟨_,closed,rfl,view,_,read,by simp [ByteView.external,key,ByteRegion.stored?]; assumption,rfl⟩

/-- Restoration cannot change storage through a descriptor carrying its own immutable bytes. -/
theorem immutable_restore (returns : op.restore? = some (i,src))
    (read : readByteView s i = .ok view) (immutable : ¬view.external)
    (ran : runOp policy s m op = .ok out) : out = ⟨true,s,m⟩ := by
  cases op <;> try contradiction
  case restore root loan count elem edit =>
    cases returns
    obtain ⟨_,closed,ok,update⟩ := restored ran
    obtain ⟨_,lookup,mem⟩ := closed.retired
    cases Except.ok.inj (read.symm.trans lookup)
    have none_ : view.region.stored? = none := by simpa [ByteView.external] using immutable
    simp only [none_,Option.elim] at mem
    have same : out.slots = s := by
      cases edit
      · exact update
      obtain ⟨_,_,eq,result,frame⟩ := update
      cases Except.ok.inj (read.symm.trans eq)
      rw [if_neg immutable] at result
      rw [frame,result,closed.slots]
    cases out
    simp_all

end Vive.Core.Reference.ElementLoan
