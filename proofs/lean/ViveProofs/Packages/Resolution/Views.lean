-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Types
import ViveProofs.Typing.Allocation
import Vive.Core.Disposal.Issued
import Vive.Core.Requirements.Inference

/-! Relate the generic worker in a deployed instance to the numbered
    procedure that the compiler checked in its admission graph. -/
namespace ViveProofs.Packages.Resolution

open Vive.Core AdmissionInstances
open ProcFlow (Visited)

def Noncall (op : Op) := ∀ n ts args windows, op ≠ .call n ts args windows

structure InstanceView (q r : CheckedProc) (bs : List (String × Ty)) : Prop where
  local_ : q.LocalBody ↔ r.LocalBody
  types : ∀ i, (Check.slotAt r.decl i).ty = (Check.slotAt q.decl i).ty.subst bs
  visible : ∀ pc, Visited q.code pc → Visited r.code pc
  operation : ∀ {pc : Nat} {op y z}, q.code[pc]? = some (.step op y z) → Noncall op →
    ∃ f : ReadMap, f.Typed r.decl.slots.toArray ∧ r.code[pc]? = some (.step (f.operation op) y z)

private theorem selected_edges (m : MethodTable) (ys : List (ProcInstance × String)) (bs) (ins : Instr) (sym) :
    Instr.successors (calls m ys bs ins sym) = Instr.successors ins := by
  unfold calls
  split <;> try rfl
  dsimp only
  repeat' first | rfl | split

private theorem unchanged (h : Noncall op) : calls m ys bs (.step op y z) sym = .step op y z := by
  cases op <;> try rfl
  exact (h _ _ _ _ rfl).elim

private theorem at_pc (d : AdmissionInstances.Dispatch) (bs : List (String × Ty)) (q : CheckedProc)
    (hit : q.code[(pc : Nat)]? = some ins) :
    ∃ f : ReadMap, f.Typed q.decl.slots.toArray ∧ (bindCalls d bs q).code[pc]? =
      some (f.instruction (calls d.methods d.names bs ins (!q.decl.params.isEmpty))) := by
  let fn := fun ins => calls d.methods d.names bs ins (!q.decl.params.isEmpty)
  obtain ⟨f,ty,read_⟩ := SSA.build_typed_reads q.decl (q.code.map fn) d.signatures (fun _=>[]) pc
  rw [Array.getElem?_map,hit] at read_
  exact ⟨f,ty,read_⟩

private theorem at_visit (d : AdmissionInstances.Dispatch) (bs) (q : CheckedProc) (live : Visited q.code pc) :
    Visited (bindCalls d bs q).code pc := by
  induction live with
  | entry => exact .entry
  | edge _ hit next ih =>
    obtain ⟨_,_,read_⟩ := at_pc d bs q hit
    exact .edge ih read_ (by rwa [Typing.Allocation.successors_eq,selected_edges])

private theorem retyped {a b : Proc} (h : b.slots = a.slots.map (fun s => {s with ty := s.ty.subst bs})) (i : Nat) :
    (Check.slotAt b i).ty = (Check.slotAt a i).ty.subst bs := by
  rw [←Check.indexedSlot,←Check.indexedSlot,h]
  cases val : a.slots[i]? <;> simp [getElem!_def,val]
  change _ = Ty.subst (Ty.integer _) _
  simp only [Ty.subst]
  rfl

private theorem binding (q x : CheckedProc) (d : AdmissionInstances.Dispatch) (bs) (same : q.code = x.code)
    (loc : q.LocalBody ↔ x.LocalBody) (types : x.decl.slots = q.decl.slots.map (fun s=> {s with ty := s.ty.subst bs})) :
    InstanceView q (bindCalls d bs x) bs := by
  refine ⟨loc,retyped types,fun pc l=>at_visit d bs x (same ▸ l),?_⟩
  intro pc op y z hit ok
  rw [same] at hit
  obtain ⟨f,ty,got⟩ := at_pc d bs x hit
  rw [unchanged ok] at got
  exact ⟨f,ty,got⟩

theorem InstanceView.specialized (d : AdmissionInstances.Dispatch) (q : CheckedProc) (i : ProcInstance) (n : String) :
    InstanceView q (instantiate d q i n) (q.decl.params.zip i.types) := by
  unfold instantiate
  apply binding <;> first | rfl | simp [Proc.slots]

private theorem left {xs : List α} {ys : List β} (m : (a,b) ∈ xs.zip ys) : a ∈ xs := by
  induction xs generalizing ys with
  | nil => cases m
  | cons x xs ih =>
    cases ys
    · cases m
    rcases List.mem_cons.mp m with first|tail
    · rw [(Prod.mk.inj first).1]; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih tail)

private theorem emitted_view {p : Checked} (unique : (p.procs.map (·.decl.name)).Nodup)
    (known : p.findProc? i.name = some q) (made : view d (p.procs.zip sources) (i,n) = .ok pair) :
    pair.1 = instantiate d q i n := by
  unfold view at made
  dsimp only at made
  split at made <;> try contradiction
  rename_i v u lookup
  have use := List.find?_some lookup
  have same : v.decl.name = i.name := beq_iff_eq.mp use
  have hit : p.findProc? v.decl.name = some v := findDecl?_named unique (left (List.mem_of_find?_eq_some lookup))
  rw [same,known] at hit
  cases Option.some.inj hit
  exact (congrArg Prod.fst (Except.ok.inj made)).symm

theorem prepared_view (unique : (p.procs.map (·.decl.name)).Nodup)
    (run : AdmissionInstances.prepare p all sources = .ok (s,visits_,origins))
    (member : i ∈ all) (known : p.findProc? i.name = some q) (types : i.types ≠ []) (params : q.decl.params ≠ []) :
    Requirements.needsInference s ∧ ∃ b ∈ s.procs, InstanceView q b (q.decl.params.zip i.types) := by
  obtain ⟨n,found⟩ := Disposal.enumerated_instance_named (p:=p) member (by simp [types])
  have key := lookup_mem found
  have nonempty : (nameInstances p all).isEmpty = false := by simp [List.ne_nil_of_mem key]
  simp only [AdmissionInstances.prepare,nonempty,Bool.false_eq_true,if_false,pure_bind] at run
  obtain ⟨rows,views,eq⟩ := Result.bind_ok run
  let d := dispatchFor p (nameInstances p all)
  have choices : s.procs = p.procs.map (bindCalls d []) ++ rows.unzip.1 := by
    cases h : rows.unzip
    rw [h] at eq
    exact congrArg Checked.procs (Prod.mk.inj (Except.ok.inj eq)).1.symm
  have orig : bindCalls d [] q ∈ s.procs := by
    rw [choices]
    exact List.mem_append_left _ (List.mem_map_of_mem (findDecl?_member known).1)
  refine ⟨Requirements.on_generic orig params,instantiate d q i n,?_,.specialized ..⟩
  obtain ⟨pair,mem,hit⟩ := Requirements.mapM_member views key
  rw [choices,List.unzip_fst]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,emitted_view unique known hit⟩)

end ViveProofs.Packages.Resolution
