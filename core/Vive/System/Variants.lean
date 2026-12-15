-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.System.State

namespace Vive.System

private def kinds (updates : List (Nat × Val)) :=
  updates.map fun (i,v) => (i,v.kind)

theorem Rep.overwrite (h : Rep d t x) (ok : replaceKinds (kinds updates) t = some u) :
    Rep d u (overwrite updates x) := by
  induction updates generalizing t x with
  | nil => cases ok; exact h
  | cons e rest ih =>
    obtain ⟨i,v⟩ := e
    change (if writable t i && v.kind != .owner then replaceKinds (kinds rest) (t.set i v.kind) else none) = some u at ok
    split at ok <;> try contradiction
    rename_i here
    obtain ⟨hw,hv⟩ := Bool.and_eq_true_iff.mp here
    exact ih (h.setValue hw v (by simpa using hv)) ok

private theorem readAll (h : Rep d t x) (ids : List Nat) (ok : ids.all (fun i => t[i]? == some .word)) :
    ∃ ws, ids.mapM (getWord? x) = some ws ∧ ws.length = ids.length := by
  induction ids with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i ids ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨w,hit⟩ := h.wordAt ok.1
    obtain ⟨ws,rest,len⟩ := ih ok.2
    exact ⟨w::ws,by simp [List.mapM_cons,hit,rest],by simp [len]⟩

private theorem payload (ids : List Nat) (ws : List UInt64) (len : ids.length = ws.length) :
    kinds (ids.zip (ws.map Val.word)) = ids.map (·,Kind.word) := by
  induction ids generalizing ws with
  | nil => rfl
  | cons i ids ih =>
    cases ws with
    | nil => cases len
    | cons w ws =>
      exact congrArg ((i,Kind.word)::·) (ih ws (by simpa using len))

theorem VariantOp.sound (h : Rep d t x) {op : VariantOp} (ok : op.check t = some outs) :
    ∃ b y u, op.exec x = some (b,y) ∧ Language.pick outs b = some u ∧ Rep d u y := by
  cases op with
  | clear ids =>
    obtain ⟨u,at_,eq⟩ := Option.bind_eq_some.mp ok
    cases eq
    refine ⟨true,_,u,rfl,rfl,h.overwrite ?_⟩
    simpa [kinds,Val.kind,List.map_map,Function.comp_def] using at_
  | copy i dst =>
    obtain ⟨k,get,m⟩ := Option.bind_eq_some.mp ok
    obtain ⟨_,_,m⟩ := Option.bind_eq_some.mp m
    obtain ⟨u,at_,eq⟩ := Option.bind_eq_some.mp m
    cases eq
    obtain ⟨r,hit,kind⟩ := h.slotAt get
    refine ⟨true,overwrite [(dst,r.val)] x,u,by simp [VariantOp.exec,VariantOp.writes,hit],rfl,h.overwrite ?_⟩
    simpa [kinds,kind] using at_
  | inject dst arms tag ids =>
    obtain ⟨_,guarded,left⟩ := Option.bind_eq_some.mp ok
    obtain ⟨u,at_,eq⟩ := Option.bind_eq_some.mp left
    cases eq
    have pair : arms[tag.toNat]? = some ids.length ∧ ids.all (fun i => t[i]? == some .word) := by
      simpa [guard] using guarded
    obtain ⟨ws,read,len⟩ := readAll h ids pair.2
    let v : Variant := ⟨arms,tag,ws,by simpa [len] using pair.1⟩
    let writes := ids.map (·,Val.vacant) ++ [(dst,.variant v)]
    refine ⟨true,overwrite writes x,u,?_,rfl,h.overwrite ?_⟩
    · simp [VariantOp.exec,VariantOp.writes,read,variant?,len,pair.1,writes,v]
    · simpa [kinds,Val.kind,List.map_map,Function.comp_def,writes,v] using at_
  | openArm src tag ids =>
    cases key : t[src]? with
    | none => simp [VariantOp.check,key] at ok
    | some ty =>
      cases ty <;> simp only [VariantOp.check,key] at ok <;> try contradiction
      rename_i arms
      obtain ⟨_,test,more⟩ := Option.bind_eq_some.mp ok
      obtain ⟨u,at_,eq⟩ := Option.bind_eq_some.mp more
      cases eq
      obtain ⟨r,read,hk⟩ := h.slotAt key
      cases hv : r.val <;> simp [Val.kind,hv] at hk
      rename_i v
      by_cases hit : v.tag.toNat = tag
      · have declared : arms[tag]? = some ids.length := by simpa [guard] using test
        have valid := v.live
        rw [hit,hk,declared] at valid
        have len := Option.some.inj valid
        let writes := (src,Val.vacant)::ids.zip (v.payload.map Val.word)
        refine ⟨true,overwrite writes x,u,?_,rfl,h.overwrite ?_⟩
        · simp [VariantOp.exec,VariantOp.writes,read,hv,hit,len,guard,writes]
        · change replaceKinds ((src,.vacant)::kinds (ids.zip (v.payload.map Val.word))) t = some u
          rw [payload ids _ len]
          exact at_
      · exact ⟨false,x,t,by simp [VariantOp.exec,VariantOp.writes,read,hv,hit,overwrite],rfl,h⟩

end Vive.System
