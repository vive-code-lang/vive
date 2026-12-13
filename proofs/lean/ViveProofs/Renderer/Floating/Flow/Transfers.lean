-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Frame
import ViveProofs.Renderer.Floating.Flow.Objects
import ViveProofs.Renderer.Boolean.Computation
import Vive.Core.Reference.Typing.Simple

/-!
# Retirement and transfer of scalar objects

The source slot becomes vacant upon retirement or movement. Its C
object stays allocated and may retain stale bits. For every live
source slot, the typing and layout proofs recover a word or raw IEEE
value, whose drop preserves the heap. Movement copies that value
before the destination becomes live.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Arithmetic (AtPhysicalFrame AtFrame)
open Typed
open Native.FloatingC.Flow (Signature Places locations homes localStorage bitCast bitTransfer)
open Vive.C.Floating (Worker Fragment)
open Vive.C.Scalar (Variable Address Store CType Number)
open FrameOccupancy.Composition (Shaped)

variable {vs : Places} {q : CheckedProc} {pc : Nat} {slots : Slots} {w : Worker} {i j : Nat} {x y : Variable}

theorem storageAt (sig : Signature q w) (inside : i < q.decl.slots.length) :
    ∃ ty, localStorage ((Typing.env p q.decl plan).ty i) = some ty := by
  have kinds : ∀ slot ∈ q.decl.slots, (localStorage slot.ty).isSome := by
    intro slot h
    rcases List.mem_append.mp h with par | loc
    · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp par
      have pos := getElem?_pos w.params j ((arity sig) ▸ (List.getElem?_eq_some_iff.mp hit).1)
      simp [localStorage,param_type sig pos hit]; split <;> rfl
    · exact sig.2 _ loc
  have got := getElem?_pos q.decl.slots i inside
  obtain ⟨ty,h⟩ := Option.isSome_iff_exists.mp (kinds _ (List.mem_of_getElem? got))
  exact ⟨ty,by simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,got] using h⟩

theorem releases [Resources] (kind : localStorage ty = some carrier)
    (shape : Shaped rs (FrameOccupancy.Composition.layout rs ty) v) :
    release v m = m ∧ ∃ n, representation v = some n := by
  unfold localStorage at kind
  split at kind
  · subst ty
    cases kind
    change Shaped rs .word v at shape
    cases shape
    exact ⟨by rw [release],_,rfl⟩
  cases ty <;> try contradiction
  all_goals cases shape; exact ⟨by rw [release],_,rfl⟩

theorem clearing (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.clear i) yes no)) :
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! i none⟩ [] mem) ∧
    AtPhysicalFrame p root notes ⟨q,yes,slots.set! i none⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have ran : runOp policy slots mem (.clear i) = .ok ⟨true,slots.set! i none,mem⟩ := rfl
  refine ⟨by simp [advance,hit,ran,bind,Except.bind,pure,Except.pure], flow .success ?_⟩
  exact (st.retire _).simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?])

theorem dropping (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (sig : Signature q w) (hit : q.code[pc]? = some (.step (.drop i) yes no)) :
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! i none⟩ [] mem) ∧
    AtPhysicalFrame p root notes ⟨q,yes,slots.set! i none⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have state := st.retire (.drop i)
  obtain ⟨v,got,shape⟩ := state.read ((reads.2.1 (.take,i) List.mem_cons_self).1.1)
  have lt := (Array.getElem?_eq_some_iff.mp (Renderer.Workers.live_cell got)).1
  obtain ⟨_,kind⟩ := storageAt sig ((width here) ▸ lt)
  obtain ⟨free,_⟩ := releases (m := mem) kind shape
  have ran : runOp policy slots mem (.drop i) = .ok ⟨true,slots.set! i none,mem⟩ := by
    simp [runOp,got,bind,Except.bind,pure,Except.pure,free]
  refine ⟨by simp [advance,hit,ran,bind,Except.bind,pure,Except.pure], flow .success ?_⟩
  exact state.simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?])

abbrev previous (s : Slots) (take : Bool) (i : Nat) := if take then s.set! i none else s
abbrev passed (s : Slots) (take : Bool) (i j : Nat) (v : Value) := (previous s take i).set! j (some v)

open Native.FloatingC.Flow (transfer)

theorem passing (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (sig : Signature q w) (hit : q.code[pc]? = some (.step (transfer take i j) yes no)) :
    ∃ v n, slots[i]? = some (some v) ∧ representation v = some n ∧
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,passed slots take i j v⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,yes,passed slots take i j v⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  let op := transfer take i j
  have state := st.retire op
  obtain ⟨v,got,shape⟩ := state.read (i := i) (by
    cases take
    · exact (reads.2.1 (.read,i) List.mem_cons_self).1
    · exact (reads.2.1 (.take,i) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1)
  have lt := (Array.getElem?_eq_some_iff.mp (Renderer.Workers.live_cell got)).1
  obtain ⟨_,kind⟩ := storageAt sig ((width here) ▸ lt)
  obtain ⟨_,n,rep⟩ := releases (m := mem) kind shape
  have ran : runOp policy slots mem (transfer take i j) = .ok ⟨true,passed slots take i j v,mem⟩ := by
    cases take <;> simp [transfer,runOp,scalarResult,got,bind,Except.bind,pure,Except.pure,passed,previous]
  refine ⟨v,n,?_,rep,?_,flow .success ?_⟩
  · apply Option.join_eq_some.mp
    rw [← CallInventory.value_eq_join]
    exact FrameOccupancy.Composition.source_slot got
  · cases take <;> simp only [transfer, Bool.false_eq_true, ↓reduceIte] at hit ran <;>
      simp [advance,hit,ran,bind,Except.bind,pure,Except.pure]
  · cases take
    · exact state.scalar types reads ran
    · exact state.simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?,transfer])

private theorem store_value {addr : Address} {store : Store} (obj : Space vs addr store slots)
    (sep : Separate (homes vs) addr j) (dst : vs j = some y)
    (kind : y.ty = (physical y.ty v n).ty) (rep : representation v = some n)
    (computed : Plain.Stores (lookup addr store) e y.ty (physical y.ty v n).val)
    (hit : w.fetch pc_ = some (FloatingC.Flow.assignment y e next)) :
    ∃ after, w.step host addr ⟨pc_,store⟩ = .running ⟨Vive.C.label next,after⟩ ∧
      Space vs addr after (slots.set! j (some v)) := by
  obtain ⟨bits,at_,_⟩ := obj _ _ dst
  obtain ⟨_,eval,cast⟩ := computed
  refine ⟨_,?_,obj.put sep dst kind rep⟩
  unfold lookup at eval
  simp [Vive.C.Scalar.State.enter] at eval
  simp [Worker.step,hit,FloatingC.Flow.assignment,Fragment.exec,Vive.C.Floating.redirect,
    Vive.C.Floating.Formula.eval,eval,Vive.C.Scalar.State.write,Vive.C.Scalar.State.lookup,
    Vive.C.Scalar.State.enter,at_,guard,cast]

theorem copied (take : Bool) {addr : Address} {store : Store} (obj : Space vs addr store slots) (sep : Separate (homes vs) addr j)
    (src : vs i = some x) (dst : vs j = some y) (kind : y.ty = x.ty)
    (read : slots[i]? = some (some v)) (rep : representation v = some n)
    (hit : w.fetch pc_ = some (FloatingC.Flow.assignment y (.load (.outer x.place)) next)) :
    ∃ after, w.step host addr ⟨pc_,store⟩ = .running ⟨Vive.C.label next,after⟩ ∧
      Space vs addr after (passed slots take i j v) := by
  obtain ⟨ty_,eval⟩ := obj.load src read rep
  have keep : Space vs addr store (previous slots take i) := by
    cases take
    · exact obj
    · exact obj.vacate i
  rw [←kind] at ty_ eval
  have fit := physical_fits (t:=y.ty) rep
  rw [←ty_] at fit
  exact store_value keep sep dst ty_ rep ⟨_,eval,convert_id fit⟩ hit

private theorem carrier_bits (sign : Bool) (x : UInt64) :
    intWord ((IntRep.mk sign .u64).decode x) = x := by
  rw [Arithmetic.decode_eq]
  exact bits64 sign x

private theorem reinterpreted (sign : Bool) (x : UInt64) :
    (IntOp.mk .bits ⟨!sign,.u64⟩ (IntDomain.full ⟨sign,.u64⟩)).eval x 0 = some x := by
  change some (intWord ((IntRep.mk sign .u64).decode (intWord ((IntRep.mk (!sign) .u64).decode x)))) = _
  rw [carrier_bits,carrier_bits]

theorem transferring (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (bitTransfer sign i j) yes no)) :
    ∃ z, slots[i]? = some (some (.word z)) ∧
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! j (some (.word z))⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,yes,slots.set! j (some (.word z))⟩ := by
  obtain ⟨_,st,types,reads,flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have state := st.retire (bitTransfer sign i j)
  obtain ⟨v,got,shape⟩ := state.read (reads.1 i List.mem_cons_self)
  obtain ⟨_,_,_,_,d,dom,rep,source,_⟩ := types.1
  have diff : d ≠ IntDomain.octet := by
    rintro rfl
    cases congrArg IntRep.width rep
  rw [source.2,FrameOccupancy.Composition.layout_integer dom] at shape
  simp only [FrameOccupancy.Composition.Layout.integer,beq_iff_eq,diff,↓reduceIte] at shape
  cases shape
  rename_i z
  have vr : integerValue (IntDomain.full ⟨sign,.u64⟩) z = .word z := by cases sign <;> rfl
  have ran : runOp policy slots mem (bitTransfer sign i j) = .ok ⟨true,slots.set! j (some (.word z)),mem⟩ := by
    simp [bitTransfer,runOp,scalarResult,readInteger,got,bind,Except.bind,pure,Except.pure,reinterpreted,vr]
  refine ⟨_,Renderer.Workers.live_cell got,?_,flow .success (state.scalar types reads ran)⟩
  unfold bitTransfer at hit ran
  simp [advance,hit,ran,bind,Except.bind,pure,Except.pure]

theorem transferred (sign : Bool) {addr : Address} {store : Store} (obj : Space vs addr store slots)
    (sep : Separate (homes vs) addr j) (src : vs i = some x) (dst : vs j = some y)
    (source : x.ty = .fixed ⟨!sign,.u64⟩) (target : y.ty = .fixed ⟨sign,.u64⟩)
    (read : slots[i]? = some (some (.word z)))
    (hit : w.fetch pc_ = some (FloatingC.Flow.assignment y (bitCast x y) next)) :
    ∃ after, w.step host addr ⟨pc_,store⟩ = .running ⟨Vive.C.label next,after⟩ ∧
      Space vs addr after (slots.set! j (some (.word z))) := by
  let value : Number := ⟨.u64,z.toNat⟩
  have rep : representation (.word z) = some value := rfl
  have normalized (b : Bool) : physical (.fixed ⟨b,.u64⟩) (.word z) value =
      Vive.C.Scalar.converted (.fixed ⟨b,.u64⟩) z.toNat := by
    cases b
    · change value = Vive.C.Scalar.converted .u64 z.toNat
      rw [Vive.C.Scalar.converted,convert_id (word_range z)]
    · rfl
  obtain ⟨_,input⟩ := obj.load src read rep
  rw [source,normalized] at input
  refine store_value obj sep dst (by rw [target,normalized]; rfl) rep ?_ hit
  rw [bitCast,source,target,normalized]
  have first := eval_cast_eq input (convert_range (.fixed ⟨!sign,.u64⟩) z.toNat)
  have fit := convert_range (.fixed ⟨sign,.u64⟩) z.toNat
  exact ⟨_,cast_bits first ((bits64 (!sign) z).trans (bits64 sign z).symm) fit,convert_id fit⟩

private theorem flagOperand (types : Typing.HasOperands g (.scalar d op)) (form : ScalarC.Boolean.Form getter op rhs ty)
    (use : (.read,i) ∈ (Typing.operands (.scalar d op)).1) : g.ty i = .boolean := by
  cases form <;> operand_facts at use
  · rcases use with rfl | rfl
    · exact types.1.2.2
    · exact types.1.2.1
  · subst i; exact types.1.2

theorem Space.flag (obj : Space vs addr store slots) (source : ScalarC.Boolean.sourceAt vs i = some place)
    (read : readArg slots (.reg i) = .ok u) : Boolean.Input slots (lookup addr store) i place := by
  obtain ⟨v,loc,flag,rfl⟩ := Boolean.bound source
  have live := (Arithmetic.Floating.read_word_iff ..).mp read
  have rep : representation (.word u) = some ⟨.u64,u.toNat⟩ := rfl
  obtain ⟨ty,eval⟩ := obj.load loc live rep
  have fit := physical_fits (t:=v.ty) rep
  rw [←ty,flag] at fit
  rw [flag] at eval
  change Eval _ _ .boolean u.toNat at eval
  have valid : CType.boolean.Fits u.toNat := fit
  rw [←intWord_nat u] at read
  rcases (boolean_fits _).mp valid with h | h <;> rw [h] at eval read
  · exact ⟨false,read,eval⟩
  · exact ⟨true,read,eval⟩

theorem boolean (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (site : q.code[pc]? = some (.step (.scalar j op) yes no))
    (obj : Space vs addr store slots) (sep : Separate (homes vs) addr j) (dst : vs j = some y)
    (form : ScalarC.Boolean.Form (ScalarC.Boolean.sourceAt vs) op rhs y.ty)
    (hit : w.fetch pc_ = some (FloatingC.Flow.assignment y rhs yes)) :
    ∃ after s, advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,s⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,yes,s⟩ ∧
      w.step host addr ⟨pc_,store⟩ = .running ⟨Vive.C.label yes,after⟩ ∧ Space vs addr after s := by
  obtain ⟨_,st,types,reads,flow⟩ := AtFrame.instruction typed here site Realizes.weaken
  have state := st.retire (.scalar j op)
  have inputs : Boolean.Inputs (ScalarC.Boolean.sourceAt vs) slots (lookup addr store) j op := by
    intro i place use loc
    obtain ⟨_,got,shape⟩ := state.read ((reads.2.1 (.read,i) use).1)
    rw [flagOperand types form use] at shape
    cases shape
    exact obj.flag loc ((Arithmetic.Floating.read_word_iff ..).mpr (Renderer.Workers.live_cell got))
  obtain ⟨b,value,computed⟩ := Boolean.computes form inputs
  let n := intWord (ScalarC.Boolean.value b)
  have ran : runOp policy slots mem (.scalar j op) = .ok ⟨true,slots.set! j (some (.word n)),mem⟩ := by
    simp [runOp,value,bind,Except.bind,pure,Except.pure,n]
  have rep : representation (.word n) = some ⟨.u64,n.toNat⟩ := rfl
  have repr : physical y.ty (.word n) ⟨.u64,n.toNat⟩ = ⟨y.ty,ScalarC.Boolean.value b⟩ := by
    rw [Boolean.output form]
    unfold Boolean.resultType
    split <;> cases b <;> rfl
  obtain ⟨after,done,stored⟩ := store_value (host:=host) obj sep dst (by rw [repr]) rep (by rw [repr]; exact computed) hit
  refine ⟨after,_,?_,flow .success (state.scalar types reads ran),done,stored⟩
  simp [advance,site,ran,bind,Except.bind,pure,Except.pure]

end ViveProofs.Renderer.Floating.Flow
