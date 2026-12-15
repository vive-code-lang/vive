-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Initialized
import Vive.Core.Native.ObjectC.Machine.Image
import Vive.Core.Native.ObjectC.Machine.Storage

namespace Vive.Core.Native.ObjectC.Machine.Literals
open Reference
open C.Objects.Machine (Bases Literal Initialized literals)

abbrev Pool := Array (Array UInt8)
def memory (pool : Pool) (extra : Array ByteArray) : Reference.Memory :=
  {regions := pool.map ByteArray.mk ++ extra}

/-- Byte operations use offsets in the pool. A worker passing `relative_run`
    gives the same answer for every placement of the embedded constants. -/
def addresses (pool : Pool) (base : Bases) : Bases :=
  fun i => if i < pool.size then 1 else base i

/-- Untrusted placements in declaration order. `Prepared` checks both lists'
    full lengths and the contents of every occupied region. -/
def regions (q : CheckedProc) : List Nat :=
  q.decl.locals.map fun slot => slot.byteLiteral.elim 0 (·.region)

private def source (e : Literal) : ByteSource := .literal {region := e.region, data := e.data}
abbrev Fits (pool : Pool) (e : Literal) : Prop :=
  pool[e.region]? = some e.data ∧ e.data.size < 2^64

private theorem live (e : Literal) (fit : Fits pool e) :
    Live ⟨[],[],refs⟩ (addresses pool base) (memory pool extra) e.view 1 := by
  obtain ⟨slot,small⟩ := fit
  have bound := (Array.getElem?_eq_some_iff.mp slot).1
  have contents : (memory pool extra).regions[e.region]? = some (ByteArray.mk e.data) := by
    simp [memory,Array.getElem?_append_left (show e.region < (pool.map ByteArray.mk).size by simp [bound]),slot]
  have present := (Array.getElem?_eq_some_iff.mp contents).1
  have n : (memory pool extra).regions[e.region]!.size = e.data.size := by
    rw [getElem!_def, contents]; rfl
  refine ⟨⟨?_,?_⟩,?_,by simp,by simp⟩
  · simp [Interleaving.valid,ByteRegion.valid,ByteRegion.stored?,ByteView.extent_eq,logical,Literal.view,present,n,narrow small]
    simp [memory]
  · exact n.symm ▸ small
  · simp [addresses,Literal.view,bound,n]; omega

/-- The selected C prologue agrees with each local source, including
    vacant places and the exact declared bytes at each pool index. -/
def Prepared (pool : Pool) (ctx : Scope) (q : CheckedProc) (locals : Array (Option Literal)) :=
  ctx.alignments.align = [] ∧ ctx.alignments.borrowed = [] ∧
  ctx.vars.length = q.decl.args.length + locals.size ∧ ctx.kinds.size = ctx.vars.length ∧
  q.decl.locals.toArray.map (·.byteSource) = locals.map (·.map source) ∧
  ∀ i ∈ List.range locals.size, ∀ e ∈ locals[i]!, Fits pool e ∧ ctx.kinds[q.decl.args.length+i]? = some (.view 1)

instance [DecidableEq ByteSource] : Decidable (Prepared pool ctx q locals) := by
  unfold Prepared
  infer_instance

theorem Prepared.entry (h : Prepared pool ctx q locals)
    (supplied : InitialCells q.decl.args.length ctx base (memory pool extra) s c) :
    Match ctx (addresses pool base) (memory pool extra) (entrySlots q s) (c ++ literals locals) := by
  obtain ⟨align,borrowed,size,count,sources,fit⟩ := h
  have shapes : ctx.alignments = ⟨[],[],ctx.alignments.references⟩ := by cases hx : ctx.alignments <;> simp_all
  have st : InitialCells q.decl.args.length ctx (addresses pool base) (memory pool extra) s c := by
    apply supplied.preserved (m' := memory pool extra) _ (by intros; rfl)
    intro d w ro current
    refine ⟨current.resident,?_,by simp [align],current.protectedRegion⟩
    unfold addresses
    split
    · have small := current.resident.extent
      simp only [UInt64.toNat_one]
      omega
    · exact current.span
  let value := fun (origin : Option ByteSource) => origin.bind (initialView s)
  have initial : entrySlots q s = s ++ (locals.map (fun o => value (o.map source))) := by
    unfold entrySlots
    congr 1
    change q.decl.locals.toArray.map (fun slot => value slot.byteSource) = _
    have eq := congrArg (Array.map value) sources
    simpa [Array.map_map,Function.comp_def] using eq
  rw [initial]
  refine ⟨by simp [st.width,count,size],by simp [st.size,size,literals],by simp [count],?_⟩
  intro i v hi hv
  by_cases arg : i < q.decl.args.length
  · rw [Array.getElem?_append_left (by rwa [st.width])] at hv
    rw [Array.getElem?_append_left (by rwa [st.size])]
    exact st.has arg hv
  have j : i-q.decl.args.length < locals.size := by rw [size] at hi; omega
  rw [Array.getElem?_append_right (by rw [st.width]; omega),Array.getElem?_map,st.width,Array.getElem?_eq_getElem j] at hv
  cases get_ : locals[i-q.decl.args.length] with
  | none => simp [get_,value] at hv
  | some e =>
    obtain ⟨fits,k⟩ := fit _ (List.mem_range.mpr j) e (by simp [getElem!_pos, j, get_])
    have held := Holds.view (live e (refs := ctx.alignments.references) (base := base) (extra := extra) fits)
    refine ⟨e.datum,?_,?_⟩
    · rw [Array.getElem?_append_right (by rw [st.size]; omega),literals,Array.getElem?_map,st.size,Array.getElem?_eq_getElem j,get_]
      rfl
    · have eq : v = Value.byteView (logical e.view) := by
        simpa [get_,value,initialView,source,logical,Literal.view,narrow fits.2] using hv.symm
      rw [show q.decl.args.length+(i-q.decl.args.length)=i by omega] at k
      have view : ctx.kind i = .view 1 := by simp [Scope.kind, List.getElem?_eq_getElem hi, k]
      rw [shapes,view,eq]
      exact held

structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  named : p.findProc? root = some proc
  worker : Initialized
  parsed : Initialized.find u symbol = some worker
  label : worker.code.worker.entry = C.label 0
  args : proc.decl.args.length = worker.code.worker.params.length
  ordinary : proc.decl.nativeLeaf.isNone
  declared : declarations proc worker.code
  relative : worker.code.relative
  entry : Prepared p.byteData (scope proc p.records worker.code) proc (worker.locals (regions proc))
  code : Instructions proc p worker.code

def inspect [DecidableEq ByteSource] (p : Checked) (root symbol : String) (u : C.TranslationUnit) : Option (Image p root symbol u) := do
  match named : p.findProc? root, parsed : Initialized.find u symbol with
  | some q,some w =>
    if h : w.code.worker.entry = C.label 0 ∧ q.decl.args.length = w.code.worker.params.length ∧
        q.decl.nativeLeaf.isNone ∧ declarations q w.code ∧ w.code.relative ∧
        Prepared p.byteData (scope q p.records w.code) q (w.locals (regions q)) then
      let fits ← (instructions named w.code).toOption
      return ⟨q,named,w,parsed,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,fits.down⟩
    else none
  | _,_ => none

end Vive.Core.Native.ObjectC.Machine.Literals
