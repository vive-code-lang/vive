-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Origins
import Vive.Core.Check.Anchors

/-! A paired product validates precisely the positions whose nominal
    fields may depend on a view. The two roles are selected by name. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {r : Record} {i j : Nat} {a : Field} {fields : List Nat}

structure Schema (g : Env) : Prop where
  signature : Typing.Signature g
  nominal : ∀ r ∈ g.records, Typing.Nominal g.records r
  anchors : ∀ r ∈ g.records, Typing.Anchors r

theorem Schema.scoped (h : Schema g) (bound : i < g.slots.size)
    (roots : (g.roots i).isSome) (notLoan : (g.ty i).isLoan = false) : ((g.ty i).scopedRoots? g.records).isSome := by
  have valid := (h.signature.declared bound).2
  cases eq : ((g.ty i).scopedRoots? g.records) <;> try rfl
  unfold Env.ty at eq
  simp only [Typing.RootsMatch,eq] at valid
  have some_ : (g.slot i).origins.isSome := by
    cases o : (g.slot i).origins <;> first | rfl | simp [Env.roots,Typing.origins,o] at roots
  exact Bool.noConfusion (notLoan.symm.trans (valid some_).1)

theorem named_slot (schema : Schema g) (bound : dst < g.slots.size)
    (ty : g.ty dst = .named n args) (read : g.record n = some r) :
    r.isHostView = false ∧ Typing.BindsTypes g.record r.params g.caller.params (r.params.zip args) := by
  have type_ := (schema.signature.declared bound).1
  rw [ty] at type_
  cases type_ with
  | named found len host _ _ types =>
    cases Option.some.inj (found.symm.trans read)
    exact ⟨host,.zip len types⟩

private theorem at_field (ty : g.ty dst = .named n args) (read : g.record n = some r)
    (shape : g.fields (g.ty dst) = some (fields.map g.ty)) (actual : fields[j]? = some i) :
    ∃ f : Field, r.fields[j]? = some f ∧ f.ty.subst (r.params.zip args) = g.ty i := by
  simp [ty,Env.fields,read,Option.bind_eq_some] at shape
  have eq : (r.fieldsAt args).map Field.ty = fields.map g.ty := shape.2
  have pair := congrArg (fun ts : List Ty => ts[j]?) eq
  simp [Record.fieldsAt,List.map_map,Function.comp_def,actual] at pair
  exact pair

private theorem index {fs : List Field} {i j : Nat} (unique : (fs.map Field.name).Nodup)
    (found : fs.findIdx? (·.name == name) = some i) (hit : fs[j]? = some a) (key : a.name = name) : i = j := by
  obtain ⟨inside,rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp found
  apply List.getElem?_inj (by simpa using inside) unique
  have named : fs[List.findIdx (·.name == name) fs].name = name := eq_of_beq (List.findIdx_getElem (w := inside))
  simp [inside,hit,key,named]

private theorem named_role (unique : (r.fields.map Field.name).Nodup) (bindings : (r.productBindings left right).isSome)
    (hit : r.fields[j]? = some a) (role : Typing.pairedRole r a) :
    ∃ parent, r.fieldOrigin? j (.product left right : Roots) = some parent := by
  obtain ⟨slots,lookup⟩ := Option.isSome_iff_exists.mp bindings
  obtain ⟨⟨i,k⟩,ix,entries⟩ := Option.bind_eq_some.mp lookup
  cases entries
  simp [Record.pairIndices?,Option.bind_eq_some] at ix
  obtain ⟨l,r_,labels,_,left_,right_⟩ := ix
  simp [Typing.pairedRole,labels] at role
  simp only [Record.fieldOrigin?,lookup,Option.bind_some]
  rcases role with name | name
  · rw [←index unique left_ hit name]; simp
  · rw [←index unique right_ hit name]
    cases eq : k == i <;> simp [List.lookup,eq]

private theorem paired (bindings : (r.productBindings (left : Nat) right).isSome) : r.pairedFields.isSome := by
  cases h : r.pairedFields
  · simp [Record.productBindings,Record.pairIndices?,h] at bindings
  · rfl

theorem Matched.pair (h : Matched c g) (schema : Schema g) (bound : dst < g.slots.size) (child : i < g.slots.size)
    (shape : g.fields (g.ty dst) = some (fields.map g.ty)) (member : (i,ix) ∈ fields.zipIdx)
    (built : pairedMembers c.program c.decl dst left right fields = .ok bindings) :
    (g.ty i).isLoan = false ∧ ((g.roots i).isSome → ∃ parent, (i,parent) ∈ bindings ∧
      g.roots i = some (.exact parent none) ∧ Typing.Position g s dst ix i (.product left right)) := by
  obtain ⟨n,args,r,ty,read,roles,each⟩ := h.roles built
  obtain ⟨host,subst⟩ := named_slot schema bound ty read
  have known := List.mem_of_find?_eq_some (show g.records.find? (·.name == n) = some r from by simpa [Env.record,findDecl?] using read)
  have nom := schema.nominal _ known
  have flags := schema.anchors _ known
  have empty := Option.isNone_iff_eq_none.mp (flags.paired (paired roles))
  have loc := List.mem_zipIdx_iff_getElem?.mp member
  obtain ⟨f,slot,eq⟩ := at_field ty read shape loc
  obtain ⟨no,position⟩ := nom.positions flags host empty subst (List.mem_of_getElem? slot)
  rw [eq] at no position
  refine ⟨no,fun origin => ?_⟩
  obtain ⟨parent,chosen⟩ := named_role nom.2.1 roles slot (position (schema.scoped child origin no))
  obtain ⟨j,place,binding,root⟩ := each ix parent chosen
  cases Option.some.inj (place.symm.trans loc)
  exact ⟨parent,binding,root,parent,by rw [root]; rfl,r,by rw [ty]; exact read,
    parent,chosen,by simp [Typing.directParent,flags.direct empty]⟩

def Bounded (g : Env) (dst : Nat) (ids : List Nat) :=
  dst < g.slots.size ∧ ∀ i ∈ ids, i < g.slots.size

private theorem bounds (types : Typing.HasOperands g op)
    (roles : Typing.changes op (fun _ => .vacant) .vacant =
      Typing.group fields (fun _ => .vacant) ++ [(dst,.vacant)]) : Bounded g dst fields := by
  have inside (i : Nat) (member : (i,SlotState.vacant) ∈ Typing.group fields (fun _ => .vacant) ++ [(dst,.vacant)]) :
      i < g.slots.size := by
    rw [←roles,Typing.changes_roles] at member
    obtain ⟨⟨role,j⟩,hit,eq⟩ := List.mem_filterMap.mp member
    cases role <;> cases eq <;> exact types.2.1 _ hit
  exact ⟨inside dst (by simp),fun i mem => inside i (by simp [Typing.group,mem])⟩

theorem Bounded.pack (types : Typing.HasOperands g (.pack dst fields)) : Bounded g dst fields :=
  bounds types (by simp)

theorem Bounded.unpack (types : Typing.HasOperands g (.unpack src fields)) : Bounded g src fields :=
  bounds types (by simp)

theorem Bounded.inject (types : Typing.HasOperands g (.inject dst tag fields)) : Bounded g dst fields :=
  bounds types (by simp)

theorem Bounded.caseOf (types : Typing.HasOperands g (.caseOf src tag fields false)) : Bounded g src fields :=
  bounds types (by simp)

theorem Matched.namedAt (h : Matched c g) (present : src ∈ (g.roots i).toList) : ∃ ns, (c.slot i).origins = some ns := by
  cases eq : (c.slot i).origins
  · simp [h.none_ _ eq] at present
  exact ⟨_,rfl⟩

theorem Schema.root_shape (h : Schema g) (bound : i < g.slots.size)
    (notLoan : (g.ty i).isLoan = false) (root : g.roots i = some src) :
    (∃ a, src = .exact a none) ∨ (∃ a b, src = .product a b) := by
  have valid := (h.signature.declared bound).2
  unfold Env.roots Typing.origins at root
  obtain ⟨o,named,eq⟩ := Option.map_eq_some.mp root
  unfold Typing.RootsMatch at valid
  split at valid
  · obtain ⟨_,both,_⟩ := valid
    cases o <;> simp [Slot.productRoots?,LoanOrigin.product?,named] at both
    exact .inr ⟨_,_,eq.symm⟩
  · obtain ⟨_,single,_⟩ := valid
    cases o <;> simp [Slot.exactRoot?,LoanOrigin.exact?,named] at single
    exact .inl ⟨_,eq.symm⟩
  · have loan := (valid (by simp [named])).1
    exact Bool.noConfusion (notLoan.symm.trans loan)


end Vive.Core.Check.Flow.Product
