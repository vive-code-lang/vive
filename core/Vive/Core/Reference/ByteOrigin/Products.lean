-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Route

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (source_slot gathered_value)
variable {s : Slots} {v : ByteView} {src dst i : Nat} {ids : List Nat} {xs : List Value}

private theorem fields (seen : Contains (.record xs) v) : ∃ x ∈ xs, Contains x v := by
  cases seen with | field hit inner => exact ⟨_,hit,inner⟩

private theorem assembled (values : ids.mapM (liveAt s) = .ok xs)
    (contained : ∀ v, Contains item v → ∃ x ∈ xs, Contains x v) :
    Routed s ((moveArgs s ids).set! dst (some item)) i
      (if i = dst then ids else if i ∈ ids then [] else [i]) := by
  intro view here
  rcases here.set with ⟨target,current⟩|⟨other,old⟩
  · obtain ⟨x,hit,inner⟩ := contained _ current.spec
    obtain ⟨j,member,read⟩ := gathered_value values hit
    exact ⟨j,by simpa [target] using member,.same ⟨_,read,inner⟩⟩
  · obtain ⟨unused,kept⟩ := old.moved
    exact ⟨i,by simp [other,unused],.same kept⟩

theorem Routed.pack (ran : runOp policy s m (.pack dst ids) = .ok out) :
    Routed s out.slots i (if i = dst then ids else if i ∈ ids then [] else [i]) := by
  obtain ⟨xs,read,done⟩ := Result.bind_ok ran
  cases done
  exact assembled read (fun _ seen => fields seen)

theorem Routed.inject (ran : runOp policy s m (.inject dst tag ids) = .ok out) :
    Routed s out.slots i (if i = dst then ids else if i ∈ ids then [] else [i]) := by
  obtain ⟨xs,read,done⟩ := Result.bind_ok ran
  cases done
  apply assembled read
  intro v seen
  obtain ⟨x,hit,inside⟩ := fields seen
  rcases List.mem_cons.mp hit with rfl|part
  · cases inside
  · exact ⟨_,part,inside⟩

private theorem opened (start : Slots) (wrap : Value → Value) :
    let result := (ids.zip xs).foldl (fun (slots : Slots) (j,x) => slots.set! j (some (wrap x))) start
    Present result[i]! v → Present start[i]! v ∨ i ∈ ids ∧ ∃ x ∈ xs, Contains (wrap x) v := by
  let motive (t : Slots) := Present t[i]! v → Present start[i]! v ∨ i ∈ ids ∧ ∃ x ∈ xs, Contains (wrap x) v
  apply (ids.zip xs).foldlRecOn (motive := motive) _ Or.inl
  rintro s prior ⟨k,x⟩ hit seen
  rcases seen.set with ⟨here,field⟩ | ⟨_,old⟩
  · obtain ⟨j,bound,match_⟩ := List.getElem_of_mem hit
    rw [List.getElem_zip] at match_
    obtain ⟨key,value⟩ := Prod.mk.inj match_
    exact .inr ⟨here ▸ List.mem_of_getElem key,x,List.mem_of_getElem value,field.spec⟩
  · exact prior old

private theorem spread (source : ∀ x ∈ xs, ∀ v, Contains x v → Present s[src]! v) (borrowed : Bool) :
    let initial := if borrowed then s else s.set! src none
    let result := (ids.zip xs).foldl (fun (slots : Slots) (j,x) => slots.set! j (some (if borrowed then .reference x else x))) initial
    Routed s result i (if i ∈ ids then [src,i] else if !borrowed && i == src then [] else [i]) := by
  dsimp only
  intro v read
  rcases opened (ids := ids) (xs := xs) (if borrowed then s else s.set! src none)
    (fun x => if borrowed then .reference x else x) read with first | ⟨member,x,hit,inner⟩
  · cases borrowed
    · obtain ⟨notSrc,kept⟩ := first.cleared
      refine ⟨i,?_,.same kept⟩
      simp [notSrc]; split <;> simp
    · refine ⟨i,?_,.same first⟩
      simp; split <;> simp
  · refine ⟨src,by simp [member],.same (source x hit _ ?_)⟩
    cases borrowed
    · exact inner
    · cases inner; assumption

theorem Routed.unpack (ran : runOp policy s m (.unpack src ids) = .ok out) :
    Routed s out.slots i (if i ∈ ids then [src,i] else if i = src then [] else [i]) := by
  obtain ⟨_,val,more⟩ := Result.bind_ok ran
  split at more <;> try contradiction
  cases more
  have parent := source_slot val
  have unpacked := spread (ids := ids) (i := i) (fun x hit _ inner => ⟨_,parent,Contains.field hit inner⟩) false
  simpa using unpacked

private theorem variant (here : variantAt s src borrowed = .ok (tag,xs)) (mem : x ∈ xs) (ins : Contains x v) :
    Present s[src]! v := by
  obtain ⟨parent,read,rest⟩ := Result.bind_ok here
  refine ⟨parent,source_slot read,?_⟩
  cases borrowed <;> simp only [Bool.false_eq_true,↓reduceIte,pure_bind] at rest
  case' true =>
    split at rest <;> try contradiction
    apply Contains.ref
  all_goals
    split at rest <;> try contradiction
    cases rest
    exact .field (List.mem_cons_of_mem _ mem) ins

theorem Routed.caseOf (ran : runOp policy s m (.caseOf src tag ids borrowed) = .ok out) :
    Routed s out.slots i (if !out.ok then [i] else if i ∈ ids then [src,i] else if !borrowed && i == src then [] else [i]) := by
  obtain ⟨⟨_,xs⟩,val,more⟩ := Result.bind_ok ran
  dsimp only at more
  split at more <;> cases more
  · exact .kept rfl
  · exact spread (fun _ hit _ inner => variant val hit inner) borrowed

end Vive.Core.Reference.ByteOrigin
