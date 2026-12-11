import Vive.Core.Clamped
import Vive.Core.CallBounds.Plan
import Vive.Core.OwnerCapacity
import Vive.Core.ConservedReference

namespace Vive.Core.CallBounds
open Reference

private theorem any_some {o : Option α} (h : o.any test = true) : ∃ x, o = some x ∧ test x = true := by
  cases o with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

/-- The caller supplies every entry predicate used to omit a callee load or
    store check. Each word and owner is mapped through the actual argument list. -/
theorem Site.provider_guards (site : Site p caller pc args cfg gates)
    (trace : Provider.History p policy grant caller start pc s) (shape : s.size = caller.decl.slots.length) :
    cfg.guardsHold gates (entrySlots callee (args.map (fun i => s[i]!)).toArray) := by
  have inside : site.cut.right.dst < s.size := by simpa only [shape] using site.inFrame
  obtain ⟨lo,mid,hi,cap,l,m,h,n,lm,mh,hn⟩ := site.cut.values trace.toRaw inside
  have first := OwnerHeaders.entry_word (callee := callee) (List.mem_zipIdx_iff_getElem?.mpr site.first) l
  have middle := OwnerHeaders.entry_word (callee := callee) (List.mem_zipIdx_iff_getElem?.mpr site.middle) m
  have stop := OwnerHeaders.entry_word (callee := callee) (List.mem_zipIdx_iff_getElem?.mpr site.stop) h
  have lm := UInt64.le_iff_toNat_le.mp lm
  have mh := UInt64.le_iff_toNat_le.mp mh
  have hn := UInt64.le_iff_toNat_le.mp hn
  refine ⟨by rw [first,middle]; exact lm,by rw [middle,stop]; exact mh,?_⟩
  intro g member
  obtain ⟨owner,word⟩ := g
  have accepted := List.all_eq_true.mp site.covers (owner,word) member
  obtain ⟨holds,memberWord⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨storage,atOwner,admitted⟩ := any_some holds
  obtain ⟨scalar,atWord,used⟩ := any_some memberWord
  have capacity := (site.capacity.provider_bound trace admitted).extent n
  have gotOwner : (storage,owner) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atOwner
  have gotWord : (scalar,word) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atWord
  rw [OwnerHeaders.entry_extent gotOwner]
  apply Nat.le_trans _ capacity
  simp only [List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl | rfl
  · rw [OwnerHeaders.entry_word gotWord l]
    exact Nat.le_trans lm (Nat.le_trans mh hn)
  · rw [OwnerHeaders.entry_word gotWord m]
    exact Nat.le_trans mh hn
  · rw [OwnerHeaders.entry_word gotWord h]
    exact hn

theorem Site.guards (site : Site p caller pc args cfg gates)
    (trace : History p policy caller start pc s) (shape : s.size = caller.decl.slots.length) :
    cfg.guardsHold gates (entrySlots callee (args.map (fun i => s[i]!)).toArray) :=
  site.provider_guards (Provider.History.lift (supplied := fun _ _ _ _ => False) trace) shape

/-- The call gate holds on all actual interpreter prefixes, including one
    whose continuation later faults or runs out of fuel. -/
theorem Site.on_prefix (site : Site p caller pc args cfg gates)
    (reach : Reachable p policy root rootArgs initial caller pc s)
    (member : root ∈ p.procs) (arity : rootArgs.size = root.decl.args.length) :
    cfg.guardsHold gates (entrySlots callee (args.map (fun i => s[i]!)).toArray) := by
  obtain ⟨_,path⟩ := reach.history
  exact site.guards path (reach.frame_size member arity site.arity)

end Vive.Core.CallBounds
