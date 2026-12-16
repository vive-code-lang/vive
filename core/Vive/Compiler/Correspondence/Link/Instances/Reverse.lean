-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Instances.Graph

namespace Vive.Compiler.Correspondence.Link.Instances
open Core

theorem Compatible.reverse (h : Compatible a b pc x y) : Compatible b a pc y x := by
  unfold Compatible at h
  split at h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨rfl,local_,located⟩ := h
    unfold Compatible
    split
    · contradiction
    · exact ⟨rfl,local_,fun fault => (located fault).symm⟩

theorem Body.reverse (h : Body a b) : Body b a := by
  obtain ⟨leaf,args,init,size,body,priority⟩ := h
  exact ⟨leaf.symm,args.symm,init.symm,size.symm,fun i seen => (body i (size ▸ seen)).reverse,priority.symm⟩

private theorem calls_reverse (size : a.code.size = b.code.size) (h : (y,x) ∈ calls b a) :
    (x,y) ∈ calls a b := by
  obtain ⟨pc,inRange,hit⟩ := List.mem_filterMap.mp h
  obtain ⟨_,right,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,left,done⟩ := Option.bind_eq_some.mp more
  cases done
  refine List.mem_filterMap.mpr ⟨pc,size ▸ inRange,?_⟩
  simp only [left,right]
  rfl

theorem Related.reverse (h : Related keys a b) : Related (keys.map Prod.swap) b a := by
  refine ⟨h.body.reverse,?_⟩
  intro ⟨y,x⟩ seen
  exact List.mem_map.mpr ⟨(x,y),h.callees _ (calls_reverse h.body.2.2.2.1 seen),rfl⟩

theorem Valid.reverse (v : Valid p q keys) : Valid q p (keys.map Prod.swap) := by
  intro key h
  obtain ⟨k,inKeys,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b,src,dst,same⟩ := v k inKeys
  exact ⟨b,a,dst,src,same.reverse⟩

def Certificate.reverse (v : Certificate p q key) : Certificate q p key.swap :=
  ⟨_,List.mem_map.mpr ⟨key,v.contains,rfl⟩,v.valid.reverse⟩

end Vive.Compiler.Correspondence.Link.Instances
