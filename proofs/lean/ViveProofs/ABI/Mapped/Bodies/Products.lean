-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Products
import ViveProofs.ABI.Mapped.Bodies.Frames

/-! Each ordered sequence of C field assignments has the Reference
product as its logical value. The live frame after the transfer
excludes the consumed cells. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Body (Space Cells ProductMove)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}

private theorem gather {w : Context} (h : Holds schema space mem r c s) (ids : List Nat)
    (has : ∀ i ∈ ids, (i,Products.kind w i) ∈ r) :
    ∃ ds vs, ids.mapM c = some ds ∧ ids.mapM (liveAt s) = .ok vs ∧
      ds.length = ids.length ∧ vs.length = ids.length ∧
      ∀ (j : Nat) t, (ids.map (Products.kind w))[j]? = some t → Rep schema space mem t ds[j]? vs[j]? := by
  induction ids with
  | nil => exact ⟨[],[],rfl,rfl,rfl,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨ds,vs,physical,source,left,right,paired⟩ := ih (fun j m => has j (.tail i m))
    obtain ⟨x,v,held,read,rep⟩ := h.get (has i (.head _))
    refine ⟨x::ds,v::vs,by simp [List.mapM_cons,held,physical],
      by simp [List.mapM_cons,read,source,bind,Except.bind,pure,Except.pure],by simp [left],by simp [right],?_⟩
    intro j t hit
    cases j with
    | zero => cases Option.some.inj hit; exact rep
    | succ j => exact paired j t hit

private def consumed (s : Slots) (ids : List Nat) := ids.foldl (fun acc i => acc.set! i none) s

@[simp] private theorem consumed_size (s : Slots) (ids : List Nat) : (consumed s ids).size = s.size := by
  induction ids generalizing s with
  | nil => rfl
  | cons i is ih => change (consumed (s.set! i none) is).size = _; rw [ih]; simp

private theorem retired (ids : List Nat) (h : Holds schema space mem r c s) :
    Holds schema space mem (Products.retire r ids) c (consumed s ids) := by
  induction ids generalizing s r with
  | nil => exact h
  | cons i ids ih => exact ih (h.lost none)

private def placed (s : Slots) (ids : List Nat) (ws : List Value) :=
  (ids.zip ws).foldl (fun (acc : Slots) (i,v) => acc.set! i (some v)) s

@[simp] private theorem placed_size (s : Slots) (ids : List Nat) (ws : List Value) :
    (placed s ids ws).size = s.size := by
  induction ids generalizing s ws with
  | nil => rfl
  | cons i ids ih =>
    cases ws with
    | nil => rfl
    | cons v ws => change (placed (s.set! i (some v)) ids ws).size = _; rw [ih]; simp

private theorem filled {w : Context} (h : Holds schema space mem r c s) (ids : List Nat)
    (inside : ∀ i ∈ ids, i < s.size)
    (paired : ∀ (j : Nat) t, (ids.map (Products.kind w))[j]? = some t → Rep schema space mem t ds[j]? vs[j]?) :
    Holds schema space mem (Products.fill w r ids) (Body.scatter c ids ds) (placed s ids vs) := by
  induction ids generalizing s c r ds vs with
  | nil => exact h
  | cons i ids ih =>
    have head := paired 0 (Products.kind w i) rfl
    obtain ⟨_,_,cell,value⟩ := head.present
    cases ds with
    | nil => contradiction
    | cons x xs =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        intro j ty at_
        exact ih (h.overwrite (inside i (.head _)) head)
          (by intro j member; simpa using inside j (.tail _ member)) (fun j t hit => paired (j+1) t hit) at_

private theorem exclusive (index : schema.arm? ty tag = some range) : schema.members? ty = none := by
  obtain ⟨shape,eq,arm⟩ := Option.bind_eq_some.mp index
  cases shape with
  | fields _ => contradiction
  | arms _ _ => simp [Schema.members?,eq]

private theorem inline_shape {layout : Body.RecordShape Logical} (known : schema.shape ty = some layout) :
    (∀ t ∈ layout.members, t.forgettable) ∧ (layout.widths.getD []).length ≤ 256 := by
  unfold Schema.shape at known
  split at known <;> try contradiction
  obtain ⟨_,_,test⟩ := Option.bind_eq_some.mp known
  obtain ⟨_,_,typed⟩ := Option.bind_eq_some.mp test
  obtain ⟨_,_,result⟩ := Option.bind_eq_some.mp typed
  obtain ⟨_,safe,same⟩ := Option.bind_eq_some.mp result
  rw [Option.some.inj same] at safe
  simp [guard] at safe
  refine ⟨safe.1,?_⟩
  cases sizes : layout.widths <;> simp [sizes] at *
  exact safe.2.1

theorem tag_range (arm : schema.arm? ty tag = some span) :
    tag < schema.tags ty ∧ tag.toUInt64.toNat = tag ∧ ∀ t ∈ span.2, t.forgettable := by
  obtain ⟨shape,eq,index⟩ := Option.bind_eq_some.mp arm
  cases shape with
  | fields _ => contradiction
  | arms widths _ =>
    obtain ⟨_,hit,part⟩ := Option.bind_eq_some.mp index
    have valid := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨passive,bounded⟩ := inline_shape eq
    change widths.length ≤ 256 at bounded
    refine ⟨by simpa [Schema.tags,eq] using valid,by simp; omega,?_⟩
    cases Option.some.inj part
    exact fun t h => passive t (List.mem_of_mem_drop (List.mem_of_mem_take h))

private theorem members_inline (fields : schema.members? ty = some ts) : ∀ t ∈ ts, t.forgettable := by
  obtain ⟨shape,eq,index⟩ := Option.bind_eq_some.mp fields
  cases shape with
  | arms _ _ => contradiction
  | fields _ => cases Option.some.inj index; exact (inline_shape eq).1

private theorem dropped_fields {ts : List Logical} {vs : List Value} (size : vs.length = ts.length)
    (passive : ∀ t ∈ ts, t.forgettable)
    (kids : ∀ (i : Nat) t, ts[i]? = some t → t.forgettable → (vs[i]?).map (release · mem) = some mem) :
    vs.foldr release mem = mem := by
  induction vs generalizing ts with
  | nil => rfl
  | cons v vs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [List.foldr_cons,ih (Nat.succ.inj size) (fun t h => passive t (.tail _ h)) (fun i t => kids (i+1) t)]
      exact Option.some.inj (kids 0 t rfl (passive t (.head _)))

theorem passive_release (rep : Rep schema space mem t x y) (passive : t.forgettable) :
    y.map (release · mem) = some mem := by
  induction rep <;> try contradiction
  all_goals change some (release _ mem) = some mem
  all_goals simp only [release,List.foldr_cons]
  case product layout _ size _ kids => rw [dropped_fields size (members_inline layout) kids]
  case tagged arm _ size _ kids => rw [dropped_fields size (tag_range arm).2.2 kids]

theorem extract_step {w : Context} (size : s.size = w.proc.decl.slots.length) (h : Holds schema space mem r c s)
    (ready : Products.Opens schema w r ty src tag first ids yes no block) :
    ∃ flag next cells,
      runOp policy s mem (.caseOf src tag ids false) = .ok ⟨flag,next,mem⟩ ∧
      block.execute space c w.worker.vars = some ⟨Vive.C.label (if flag then yes else no),cells⟩ ∧
      w.active (if flag then yes else no) ∧ next.size = w.proc.decl.slots.length ∧
      Holds schema space mem (w.row (if flag then yes else no)) cells next := by
  obtain ⟨live,requested,route⟩ := ready
  obtain ⟨_,_,physical,source,rep⟩ := h.get live
  cases rep with
  | product shape _ _ _ => simp [exclusive requested] at shape
  | @tagged _ active offset ts ds vs arm left right members =>
    obtain ⟨valid,encoded,_⟩ := tag_range arm
    have read : variantAt s src false = .ok (active,vs) := by
      simp [variantAt,source,encoded,bind,Except.bind,pure,Except.pure]
    have different (test : Nat) (known : (src,.excluded test) ∈ r) : active ≠ test := by
      have excluded := h known
      rw [physical] at excluded
      generalize s[src]?.join = v at excluded
      cases excluded with | excluded ne => exact ne
    rcases route with ⟨rfl,apart,refused⟩ | ⟨room,target,branch⟩
    · exact ⟨false,s,c,by simp [runOp,read,different _ apart,bind,Except.bind,pure,Except.pure],
        rfl,refused.1,size,h.restrict refused.2⟩
    by_cases same : active = tag
    · subst active
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (arm.symm.trans requested))
      have width : ds.length = ids.length := by simpa using left
      let moved := s.set! src none
      have inside : ∀ i ∈ ids, i < moved.size := by intro i used; simpa [moved,size] using (room i used).1
      refine ⟨true,placed moved ids vs,Body.scatter c ids ds,?_,?_,target.1,by simpa [moved] using size,
        Holds.restrict (filled (h.lost none) ids inside members) target.2⟩
      · simp [runOp,read,moved,placed,bind,Except.bind,pure,Except.pure]
      · rcases branch with ⟨rfl,_⟩ | ⟨rfl|⟨rfl,rfl⟩,_⟩ <;>
          simp [Body.Block.execute,physical,width,guard,Body.scatter,Option.filter]
    have guarded := branch.resolve_right fun ⟨_,certain⟩ =>
      different active (certain active (List.mem_range.mpr valid) same) rfl
    obtain ⟨rfl,refused⟩ := guarded
    have paired : Holds schema space mem ((src,.excluded tag)::r) c s := by
      intro i t got
      rcases List.mem_cons.mp got with eq | kept
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        rw [physical]
        have represented := h live
        rw [physical] at represented
        generalize s[i]?.join = v at represented ⊢
        cases represented with | tagged _ _ _ _ => exact .excluded same
      · exact h kept
    exact ⟨false,s,c,by simp [runOp,read,same,bind,Except.bind,pure,Except.pure],
      by simp [Body.Block.execute,physical,same,Option.filter],refused.1,size,paired.restrict refused.2⟩

theorem inject_step {w : Context} (h : Holds schema space mem r c s) (room : dst < s.size)
    (arm : schema.arm? ty tag = some (first,ids.map (Products.kind w))) (live : ∀ i ∈ ids, (i,Products.kind w i) ∈ r) :
    ∃ logical physical, runOp policy s mem (.inject dst tag ids) = .ok ⟨true,logical,mem⟩ ∧
      (Body.Block.inject dst tag first ids next).execute space c vs = some ⟨next,physical⟩ ∧
      logical.size = s.size ∧ Holds schema space mem (Products.injected schema r dst ty tag ids) physical logical := by
  obtain ⟨ds,values,physical,read,left,right,members⟩ := gather h ids live
  let s' := (consumed s ids).set! dst (some (.record (.word tag.toUInt64 :: values)))
  let c' := Body.put c dst (.tagged tag first ds)
  refine ⟨s',c',?_,?_,by simp [s'],?_⟩
  · simp [runOp,read,s',consumed,bind,Except.bind,pure,Except.pure]
  · simp [Body.Block.execute,physical,c']
  · intro j t fact
    rcases List.mem_append.mp fact with kept | fresh
    · exact Holds.overwrite (retired ids h) (by simpa using room) (.tagged arm (by simpa using left) (by simpa using right) members) kept
    obtain ⟨i,_,valid⟩ := List.mem_filterMap.mp fresh
    split at valid <;> try contradiction
    rename_i ne
    cases Option.some.inj valid
    exact Holds.overwrite (retired ids h) (by simpa using room) (.excluded (Ne.symm ne)) (List.Mem.head _)

theorem packed_move {w : Context} (size : s.size = w.proc.decl.slots.length) (h : Holds schema space mem r c s)
    (in_ : src < w.proc.decl.slots.length) (rule : Products.Ready schema w r name ⟨true,dst,ids,0⟩) :
    ∃ mid logical physical, runOp policy s mem (.pack src ids) = .ok ⟨true,mid,mem⟩ ∧
      runOp policy mid mem (.move src dst) = .ok ⟨true,logical,mem⟩ ∧
      (ProductMove.mk true dst ids 0).run c = some physical ∧ mid.size = s.size ∧ logical.size = s.size ∧
      Holds schema space mem (emit (erase (Products.retire r ids) src) dst (.product name)) physical logical := by
  obtain ⟨_,width,room,parts⟩ := rule
  obtain ⟨ds,values,physical,read,left,right,members⟩ := gather h ids parts
  let middle := (consumed s ids).set! src (some (.record values))
  let final := (middle.set! src none).set! dst (some (.record values))
  refine ⟨middle,final,Body.put c dst (.product ds),?_,?_,?_,by simp [middle],by simp [final,middle],?_⟩
  · simp [runOp,read,middle,consumed,bind,Except.bind,pure,Except.pure]
  · have live : liveAt middle src = .ok (.record values) := by
      simp [liveAt,middle,Array.set!_eq_setIfInBounds,size,in_]
    simp [runOp,live,final,bind,Except.bind,pure,Except.pure]
  · simp [ProductMove.run,physical]
  · intro i t hit
    simp only [final,middle,Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
    exact Holds.overwrite (Holds.lost (retired ids h) none) (by simpa [size] using room.1)
      (.product width (by simpa using left) (by simpa using right) members) hit

theorem product_step {w : Context} (size : s.size = w.proc.decl.slots.length) (h : Holds schema space mem r c s)
    (rule : Products.Ready schema w r name op) :
    ∃ logical physical, runOp policy s mem (Products.source op) = .ok ⟨true,logical,mem⟩ ∧
      op.run c = some physical ∧ logical.size = s.size ∧
      Holds schema space mem (Products.after w name r op) physical logical := by
  obtain ⟨pack,root,ids,start⟩ := op
  obtain ⟨first,width,room,parts⟩ := rule
  change start = 0 at first
  subst start
  cases pack with
  | true =>
    obtain ⟨ds,values,physical,read,left,right,members⟩ := gather h ids parts
    let s' := (consumed s ids).set! root (some (.record values))
    let c' := Body.put c root (.product ds)
    refine ⟨s',c',?_,?_,by simp [s'],?_⟩
    · simp [Products.source,runOp,read,s',consumed,bind,Except.bind,pure,Except.pure]
    · simp [ProductMove.run,physical,c']
    · exact Holds.overwrite (retired ids h) (by simpa [size] using room.1) (.product width (by simpa using left) (by simpa using right) members)
  | false =>
    obtain ⟨_,_,physical,read,rep⟩ := h.get parts.1
    cases rep with
    | tagged arm _ _ _ => simp [exclusive arm] at width
    | @product _ ts ds vs known left right members =>
      cases Option.some.inj (known.symm.trans width)
      have fit : ds.length = ids.length := by simpa using left
      let s' := s.set! root none
      have all : ∀ i ∈ ids, i < s'.size := by intro i member; simpa [s',size] using (parts.2 i member).1
      refine ⟨placed s' ids vs,Body.scatter c ids ds,?_,?_,by simp [s'],filled (h.lost none) ids all members⟩
      · simp [Products.source,runOp,read,s',placed,bind,Except.bind,pure,Except.pure]
      · simp [ProductMove.run,physical,fit,guard]

private theorem readMembers {path : List Nat}
    (held : Rep schema space mem ty (some physical) (some source))
    (inside : Products.memberType schema ty path = some t) :
    ∃ x v, physical.member path = some x ∧ readFields source path = .ok v ∧
      Rep schema space mem t (some x) (some v) := by
  induction path generalizing ty physical source with
  | nil => cases inside; exact ⟨_,_,rfl,rfl,held⟩
  | cons i tail ih =>
    obtain ⟨child,here,next⟩ := Option.bind_eq_some.mp inside
    cases ty <;> try contradiction
    cases held with
    | tagged arm _ _ _ => simp [exclusive arm] at here
    | @product _ ts ds vs shape left right paired =>
      have hit : ts[i]? = some child := by simpa [shape] using here
      have bound := (List.getElem?_eq_some_iff.mp hit).1
      have used : i < ds.length := by omega
      have valid : i < vs.length := by omega
      have step_ : Rep schema space mem child (some ds[i]) (some vs[i]) := by
        simpa [used,valid] using paired i child hit
      obtain ⟨x,v,got,read,eq⟩ := ih step_ next
      exact ⟨x,v,by simpa [Body.Datum.member,used] using got,
        by simpa [readFields,valid,bind,Except.bind,pure,Except.pure] using read,eq⟩

private theorem copyOne (physical : c src = some d) (field : d.member [j] = some x) :
    (ProductMove.mk false src [dst] j).run c = some (Body.put c dst x) := by
  cases d <;> try contradiction
  rename_i ds
  have hit : ds[j]? = some x := by simpa [Body.Datum.member] using field
  obtain ⟨used,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have writes : Body.scatter c [dst] (ds.drop j) = Body.put c dst ds[j] := by
    rw [List.drop_eq_getElem_cons used]
    rfl
  simp [ProductMove.run,physical,guard,show j+1 ≤ ds.length from used,writes]

/-- Field reads leave the enclosing record live at every depth. -/
theorem project_step {rev : List Nat} (h : Holds schema space mem r c s) (live : (src,.product name) ∈ r)
    (inside : Products.memberType schema (.product name) rev.reverse = some t) :
    ∃ x v, runOp policy s mem (.scalar dst (.project src ⟨false,rev⟩)) = .ok ⟨true,s.set! dst (some v),mem⟩ ∧
      (Products.projection src dst rev next).execute space c vars helpers = some ⟨next,Body.put c dst x⟩ ∧
      Rep schema space mem t (some x) (some v) := by
  obtain ⟨_,_,phys,read,paired⟩ := h.get live
  obtain ⟨x,v,got,taken,rep⟩ := readMembers paired inside
  refine ⟨x,v,?_,?_,rep⟩
  · simp [runOp,scalarResult,readPlace,readRoot,read,taken,bind,Except.bind,pure,Except.pure]
  · unfold Products.projection
    split
    · simp only [List.reverse_cons,List.reverse_nil,List.nil_append] at got
      simp [Body.Block.execute,copyOne phys got]
    · simp [Body.Block.execute,Body.Expr.eval,phys,got]

end ViveProofs.ABI.Mapped.Bodies
