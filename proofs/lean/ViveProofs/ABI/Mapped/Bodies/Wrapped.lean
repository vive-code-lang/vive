-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Calls
import ViveProofs.ABI.Mapped.Bodies.Products

namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Body (Space Cells ProductMove)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}

open Body.Transfers (fields build values assemble Paths)

private theorem writes {check : Nat → Logical → Paths → Option (Logical × Paths)}
    {read : Nat → Body.Datum → Paths → Option (Body.Datum × Paths)}
    {ts : List Logical} {xs : List Body.Datum}
    (size : xs.length = ts.length)
    (element : ∀ (i : Nat) t x, ts[i]? = some t → xs[i]? = some x →
      ∀ j p a rest, check j t p = some (a,rest) → read j x p = some (x,rest))
    (ok : fields check first ts ps = some (ys,rest)) : fields read first xs ps = some (xs,rest) := by
  induction ts generalizing xs first ps ys with
  | nil =>
    cases xs <;> try contradiction
    cases ok
    rfl
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨a,tail⟩,head_,ok⟩ := Option.bind_eq_some.mp ok
      obtain ⟨⟨_,_⟩,done_,eq⟩ := Option.bind_eq_some.mp ok
      cases eq
      have head := element 0 t x rfl rfl _ _ _ _ head_
      have more := ih (xs := xs) (by simpa using size) (fun i => element (i+1)) done_
      simp [fields,head,more]

private theorem assembled (paired : Rep schema space mem t (some x) (some v))
    (ok : build (Products.members schema) (fun t _ => t) height path_ t ps = some (result,rest)) :
    build values assemble height path_ x ps = some (x,rest) := by
  induction height generalizing t x v ps path_ result rest with
  | zero =>
    simp only [build] at ok ⊢
    split at ok <;> try contradiction
    rename_i here
    cases ok
    simp [here]
  | succ height ih =>
    rw [build] at ok ⊢
    split at ok
    · rename_i here
      cases ok
      simp [here]
    · rename_i below
      rw [if_neg below]
      obtain ⟨ts,shape,ok⟩ := Option.bind_eq_some.mp ok
      obtain ⟨_,used,ok⟩ := Option.bind_eq_some.mp ok
      obtain ⟨⟨zs,tail⟩,copied,eq⟩ := Option.bind_eq_some.mp ok
      cases eq
      cases t <;> try contradiction
      cases paired with
      | tagged arm _ _ _ => simp [Products.members,exclusive arm] at shape
      | @product _ tys ds vs inside left right each =>
        cases Option.some.inj (inside.symm.trans shape)
        have members_ : fields (fun i => build values assemble height (path_++[i])) 0 ds ps = some (ds,rest) := by
          refine writes left ?_ copied
          intro i t x hit got j p a rest valid
          have paired := each i t hit
          rw [got] at paired
          obtain ⟨_,_,_,val⟩ := paired.present
          rw [val] at paired
          exact ih paired valid
        have nonempty : ds ≠ [] := by
          intro empty
          have no : ts = [] := List.length_eq_zero_iff.mp (by simpa [empty] using left.symm)
          simp [guard,no] at used
        simp [values,nonempty,guard,members_,assemble]

theorem copied (h : Rep schema space mem t (some x) (some v))
    (ok : (Body.Transfers.copy (Products.members schema) (fun t _ => t) t ps).isSome) :
    Body.Transfers.copy values assemble x ps = some x := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  unfold Body.Transfers.copy at ok ⊢
  obtain ⟨⟨a,rest⟩,all,done_⟩ := Option.bind_eq_some.mp ok
  cases rest <;> try contradiction
  simp [assembled h all]

private theorem packOne (held : Holds schema space mem r c s)
    (same : Rep schema space mem t (some x) s[i]?.join)
    (room : dst < s.size) (shape : schema.members? name = some [t]) :
    ∃ ss, runOp policy s mem (.pack dst [i]) = .ok ⟨true,ss,mem⟩ ∧ ss.size = s.size ∧
      Holds schema space mem (erase (erase r i) dst) c ss ∧
      Rep schema space mem (.product name) (some (.product [x])) ss[dst]?.join := by
  obtain ⟨_,v,_,seen⟩ := same.present
  have live : liveAt s i = .ok v := by rw [liveAt,seen]
  let final := (s.set! i none).set! dst (some (.record [v]))
  refine ⟨final,?_,by simp [final],Holds.lost (held.lost none) _,?_⟩
  · simp [runOp,live,final,bind,Except.bind,pure,Except.pure]
  · rw [seen] at same
    have rep : Rep schema space mem (.product name) (some (.product [x])) (some (.record [v])) := by
      refine .product shape rfl rfl ?_
      intro j t hit
      cases j <;> simp at hit
      cases hit
      exact same
    simpa [final,Array.set!_eq_setIfInBounds,room] using rep

private theorem built (plan : Products.Build schema w target r pc src t depth)
    (size : s.size = w.proc.decl.slots.length) (held : Holds schema space mem r c s)
    (same : Rep schema space mem t (some x) s[src]?.join) :
    Position schema space mem policy w pc (Body.put c target (Body.Transfers.enclose depth x)) s := by
  induction plan generalizing s x with
  | done next =>
    refine .atLabel next.1 (Holds.restrict ?_ next.2)
    intro j t hit
    rcases List.mem_cons.mp hit with eq|other
    · cases eq
      simpa [Body.Transfers.enclose,Body.put] using same
    · obtain ⟨prior,ne⟩ := List.mem_filter.mp other
      have diff : j ≠ target := by simpa using ne
      simpa [Body.put,diff] using held prior
  | field site jump shape room _ ih =>
    obtain ⟨ss,ran,len,held,rep⟩ := packOne (policy := policy) held same (size ▸ room.1) shape
    exact .pending site jump ran len (ih (len.trans size) held rep)

theorem wrapped (size : s.size = w.proc.decl.slots.length) (held : Holds schema space mem r c s)
    (src_ : (src,t) ∈ r) (shape : schema.members? name = some [t]) (room : w.valid i (.product name))
    (ok : (Body.Transfers.copy (Products.members schema) (fun t _ => t) t ps).isSome)
    (plan : Products.Build schema w dst (erase (erase r src) i) y i (.product name) depth) :
    ∃ ss value, runOp policy s mem (.pack i [src]) = .ok ⟨true,ss,mem⟩ ∧ ss.size = s.size ∧
      Body.Transfers.enclosed c src (depth+1) ps = some value ∧
      Position schema space mem policy w y (Body.put c dst value) ss := by
  obtain ⟨x,v,physical,_,paired⟩ := held.get src_
  obtain ⟨ss,ran,len,after_,new⟩ := packOne (policy := policy) held (physical ▸ held src_) (size ▸ room.1) shape
  refine ⟨ss,_,ran,len,?_,built plan (len.trans size) after_ new⟩
  simp [Body.Transfers.enclosed,Body.Transfers.enclose,physical,copied paired ok]
end ViveProofs.ABI.Mapped.Bodies
