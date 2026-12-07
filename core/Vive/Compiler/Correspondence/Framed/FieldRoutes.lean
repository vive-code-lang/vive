-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.FieldLoans

/-! A named route through typed record fields has the same prefix
    relation as its route through declared field ordinals. This lets
    us state access separation in either representation. -/
namespace Vive.Compiler.Correspondence.Framed.FieldLoan
open Core
variable {p : Frame.Order.Program}

theorem Declared.ordinal (a : Declared rs origin ty key i sub) (b : Declared rs origin ty other i next) :
    key = other ∧ sub = next := by
  obtain ⟨tag,args,r,f,rfl,hit,_,_,_,_,at_,h,t⟩ := a
  obtain ⟨_,_,_,_,same,lookup,_,_,_,_,get,k,u⟩ := b
  cases same
  cases Option.some.inj (hit.symm.trans lookup)
  cases Option.some.inj (at_.symm.trans get)
  exact ⟨h.symm.trans k,t.symm.trans u⟩

theorem Declared.named (a : Declared rs origin ty key i sub) (b : Declared rs origin ty key j next) :
    i = j ∧ sub = next :=
  Prod.mk.inj (Except.ok.inj (a.lookup.symm.trans b.lookup))

private theorem declared_base (field : declared p ty key i sub) : declared p (owner ty).2 key i sub := by
  have eq : (owner ty).2 = ty := by
    obtain ⟨_,_,_,_,rfl,_⟩ := field
    rfl
  rw [eq]
  exact field

/-- At a shared reference the member lookup uses its referent.
    Ordinals count from zero in the instantiated nominal product. -/
inductive Route (p : Frame.Order.Program) : Ty → List String → List Nat → Ty → Prop
  | root : Route p ty [] [] ty
  | step (field : declared p (owner ty).2 key i sub) (next : Route p sub ks js out) :
      Route p ty (key::ks) (i::js) out

private theorem viaLayout (field : Layout p.context.linked.records (ValueInputs.bodyScope p.script.frame).layoutSite ty ks is_ t) :
    Route p ty ks is_ t := by
  induction field with
  | root => exact .root
  | field h _ ih => exact .step (declared_base h) ih

def ordinals (p : Frame.Order.Program) (slot : Nat) (keys : List String) (path : PlacePath) :=
  (trail p slot keys).map Node.ordinal ++ path.fieldsRev.reverse

theorem Route.typed (read_ : locate p slot keys kind = .ok (base,path)) :
    ∃ ty, Route p (typeOf p slot) keys (ordinals p slot keys path) ty := by
  induction keys generalizing slot kind with
  | nil => cases read_; exact ⟨_,.root⟩
  | cons k ks ih =>
    cases picked : child? p slot k with
    | some sub =>
      rw [locate,picked] at read_
      obtain ⟨i,s,get,home,field⟩ := child_spec picked
      obtain ⟨ty,rest⟩ := ih read_
      have t : typeOf p sub = s.ty := by simp [typeOf,slots,get]
      have link : ((slots p)[sub]?).bind (·.placeHome) = some (slot,i) := by simp [slots,get,home]
      refine ⟨ty,?_⟩
      rw [ordinals,trail,picked]
      simp only [link,Option.map_some,Option.getD_some,List.map_cons,List.cons_append]
      exact .step (declared_base (t.symm ▸ field)) rest
    | none =>
      rw [locate,picked] at read_
      obtain ⟨where_,get,eq⟩ := Result.bind_ok read_
      cases eq
      obtain ⟨⟨path_,t⟩,layout,same⟩ := Result.bind_ok get
      cases same
      have h := (Layout.of_resolve layout).2
      rw [ordinals,trail,picked]
      simp only [List.map_nil,List.nil_append]
      generalize path_.fieldsRev.reverse = ids at *
      cases h with | field head rest => exact ⟨_,.step head (viaLayout rest)⟩

theorem Route.prefix {ks ls : List String} {is_ js : List Nat}
    (a : Route p ty ks is_ sub) (b : Route p ty ls js t) : ks <+: ls ↔ is_ <+: js := by
  induction a generalizing ls js t with
  | root => simp
  | step head rest ih =>
    cases b with
    | root => simp
    | step key tail_ =>
      rw [List.cons_prefix_cons,List.cons_prefix_cons]
      constructor
      · rintro ⟨rfl,pre⟩
        obtain ⟨rfl,rfl⟩ := Declared.named head key
        exact ⟨rfl,(ih tail_).mp pre⟩
      · rintro ⟨rfl,pre⟩
        obtain ⟨rfl,rfl⟩ := Declared.ordinal head key
        exact ⟨rfl,(ih tail_).mpr pre⟩

end Vive.Compiler.Correspondence.Framed.FieldLoan
