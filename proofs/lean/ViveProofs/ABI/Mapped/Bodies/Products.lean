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

private theorem gather (h : Holds schema space mem r c s) (ids : List Nat) (has : ∀ i ∈ ids, (i,.word) ∈ r) :
    ∃ words : List UInt64, ids.mapM (Body.scalarWord c) = some words ∧
      ids.mapM (liveAt s) = .ok (words.map Value.word) ∧ words.length = ids.length := by
  induction ids with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨ws,physical,source,size⟩ := ih (fun j m => has j (.tail i m))
    obtain ⟨_,_,held,read,logical⟩ := h.get (has i (.head _))
    cases logical with
    | @word v =>
      exact ⟨v::ws,by simp [List.mapM_cons,Body.scalarWord,held,physical],
        by simp [List.mapM_cons,read,source,bind,Except.bind,pure,Except.pure],by simp [size]⟩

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

private def placed (s : Slots) (ids : List Nat) (ws : List UInt64) :=
  (ids.zip (ws.map Value.word)).foldl (fun (acc : Slots) (i,v) => acc.set! i (some v)) s

@[simp] private theorem placed_size (s : Slots) (ids : List Nat) (ws : List UInt64) :
    (placed s ids ws).size = s.size := by
  induction ids generalizing s ws with
  | nil => rfl
  | cons i ids ih =>
    cases ws with
    | nil => rfl
    | cons v ws => change (placed (s.set! i (some (.word v))) ids ws).size = _; rw [ih]; simp

private theorem filled (h : Holds schema space mem r c s) (ids : List Nat) (ws : List UInt64)
    (inside : ∀ i ∈ ids, i < s.size) (fit : ids.length = ws.length) :
    Holds schema space mem (Products.fill r ids) (Body.scatter c ids ws) (placed s ids ws) := by
  induction ids generalizing s c r ws with
  | nil => exact h
  | cons i ids ih =>
    cases ws with
    | nil => contradiction
    | cons n ns =>
      have hi := inside i (.head _)
      intro j ty at_
      exact ih (h.overwrite hi (.word (n := n))) ns
        (by intro j mem_; simpa using inside j (.tail _ mem_)) (Nat.succ.inj fit) at_

private theorem exclusive (index : schema.arm? ty tag = some range) : schema.arity ty = none := by
  obtain ⟨shape,eq,arm⟩ := Option.bind_eq_some.mp index
  cases shape with
  | fields _ => contradiction
  | arms _ => simp [Schema.arity,eq]

private theorem limit (shape : schema.shape ty = some (.arms widths)) : widths.length ≤ 256 := by
  unfold Schema.shape at shape
  split at shape <;> try contradiction
  obtain ⟨decl,_,test⟩ := Option.bind_eq_some.mp shape
  obtain ⟨_,_,result⟩ := Option.bind_eq_some.mp test
  by_cases empty : decl.cases.isEmpty
  · simp [empty] at result
  · simp [empty,guard] at result
    by_cases small : decl.cases.length ≤ 256
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp result
      cases Option.some.inj eq
      simpa using small
    · simp [small] at result; contradiction

private theorem in_range (arm : schema.arm? ty tag = some span) :
    tag < schema.tags ty ∧ tag.toUInt64.toNat = tag := by
  obtain ⟨shape,eq,index⟩ := Option.bind_eq_some.mp arm
  cases shape with
  | fields _ => contradiction
  | arms widths =>
    obtain ⟨_,hit,_⟩ := Option.bind_eq_some.mp index
    have valid := (List.getElem?_eq_some_iff.mp hit).1
    have bounded := limit eq
    exact ⟨by simpa [Schema.tags,eq] using valid,by simp; omega⟩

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
  | product shape => simp [exclusive requested] at shape
  | @tagged _ active offset words arm =>
    obtain ⟨valid,encoded⟩ := in_range arm
    have read : variantAt s src false = .ok (active,words.map Value.word) := by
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
      obtain ⟨rfl,width⟩ := Prod.mk.inj (Option.some.inj (arm.symm.trans requested))
      let moved := s.set! src none
      have inside : ∀ i ∈ ids, i < moved.size := by intro i used; simpa [moved,size] using (room i used).1
      refine ⟨true,placed moved ids words,Body.scatter c ids words,?_,?_,target.1,by simpa [moved] using size,
        Holds.restrict (filled (h.lost none) ids words inside width.symm) target.2⟩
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
        cases represented with | tagged _ => exact .excluded same
      · exact h kept
    exact ⟨false,s,c,by simp [runOp,read,same,bind,Except.bind,pure,Except.pure],
      by simp [Body.Block.execute,physical,same,Option.filter],refused.1,size,paired.restrict refused.2⟩

theorem inject_step (h : Holds schema space mem r c s) (room : dst < s.size)
    (arm : schema.arm? ty tag = some (first,ids.length)) (live : ∀ i ∈ ids, (i,.word) ∈ r) :
    ∃ logical physical, runOp policy s mem (.inject dst tag ids) = .ok ⟨true,logical,mem⟩ ∧
      (Body.Block.inject dst tag first ids next).execute space c vs = some ⟨next,physical⟩ ∧
      logical.size = s.size ∧ Holds schema space mem (Products.injected schema r dst ty tag ids) physical logical := by
  obtain ⟨ws,physical,read,fit⟩ := gather h ids live
  let s' := (consumed s ids).set! dst (some (.record (.word tag.toUInt64 :: ws.map Value.word)))
  let c' := Body.put c dst (.tagged tag first ws)
  refine ⟨s',c',?_,?_,by simp [s'],?_⟩
  · simp [runOp,read,s',consumed,bind,Except.bind,pure,Except.pure]
  · simp [Body.Block.execute,physical,c']
  · intro j t fact
    rcases List.mem_append.mp fact with kept | fresh
    · exact Holds.overwrite (retired ids h) (by simpa using room) (.tagged (fit.symm ▸ arm)) kept
    obtain ⟨i,_,valid⟩ := List.mem_filterMap.mp fresh
    split at valid <;> try contradiction
    rename_i ne
    cases Option.some.inj valid
    exact Holds.overwrite (retired ids h) (by simpa using room) (.excluded (Ne.symm ne)) (List.Mem.head _)

theorem product_step {w : Context} (size : s.size = w.proc.decl.slots.length) (h : Holds schema space mem r c s)
    (rule : Products.Ready schema w r name op) :
    ∃ logical physical, runOp policy s mem (Products.source op) = .ok ⟨true,logical,mem⟩ ∧
      op.run c = some physical ∧ logical.size = s.size ∧
      Holds schema space mem (Products.after name r op) physical logical := by
  obtain ⟨pack,root,ids,start⟩ := op
  obtain ⟨first,width,room,parts⟩ := rule
  change start = 0 at first
  subst start
  cases pack with
  | true =>
    obtain ⟨ws,physical,read,fit⟩ := gather h ids parts
    let s' := (consumed s ids).set! root (some (.record (ws.map Value.word)))
    let c' := Body.put c root (.product ws)
    refine ⟨s',c',?_,?_,by simp [s'],?_⟩
    · simp [Products.source,runOp,read,s',consumed,bind,Except.bind,pure,Except.pure]
    · simp [ProductMove.run,physical,c']
    · exact Holds.overwrite (retired ids h) (by simpa [size] using room.1) (.product (fit.symm ▸ width))
  | false =>
    obtain ⟨_,_,physical,read,rep⟩ := h.get parts.1
    cases rep with
    | tagged arm => simp [exclusive arm] at width
    | @product _ ws known =>
      have fit : ws.length = ids.length := Option.some.inj (known.symm.trans width)
      let s' := s.set! root none
      have all : ∀ i ∈ ids, i < s'.size := by intro i member; simpa [s',size] using (parts.2 i member).1
      refine ⟨placed s' ids ws,Body.scatter c ids ws,?_,?_,by simp [s'],filled (h.lost none) ids ws all fit.symm⟩
      · simp [Products.source,runOp,read,s',placed,bind,Except.bind,pure,Except.pure]
      · simp [ProductMove.run,physical,fit,guard]

private theorem single (ids : List UInt64) (h : j < ids.length) :
    Body.scatter c [dst] (ids.drop j) = Body.put c dst (.word ids[j]) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

/-- Reading an individual member keeps the record available. -/
theorem project_step (h : Holds schema space mem r c s) (live : (src,.product name) ∈ r)
    (inside : (schema.arity name).any (j < ·)) :
    ∃ value, runOp policy s mem (.scalar dst (.project src ⟨false,[j]⟩)) = .ok ⟨true,s.set! dst (some (.word value)),mem⟩ ∧
      (ProductMove.mk false src [dst] j).run c = some (Body.put c dst (.word value)) := by
  obtain ⟨_,_,phys,read,paired⟩ := h.get live
  cases paired with
  | tagged arm => simp [exclusive arm] at inside
  | @product _ ws size =>
    have used : j < ws.length := by simpa [size] using inside
    refine ⟨ws[j],?_,?_⟩
    · simp [runOp,scalarResult,readPlace,readRoot,read,readFields,used,bind,Except.bind,pure,Except.pure]
    · simp [ProductMove.run,phys,guard,show j+1 ≤ ws.length from used,single ws used]

end ViveProofs.ABI.Mapped.Bodies
