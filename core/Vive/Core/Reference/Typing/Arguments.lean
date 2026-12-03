-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Rules
import Vive.Core.Reference.Typing.Frame
import Vive.Core.Reference.FrameOccupancy.Composition

/-! Relate the public parameters and the lexical locals of an actual
    activation to its entry and return contexts in declarative typing. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Shaped layout Inputs Outputs)

variable {q : CheckedProc} {slot : Slot} {i j : Nat} {b : Bool}

structure Payload (rs : List Record) (t : Ty) (live : Bool) (v : Option Value) : Prop where
  present : v.isSome = live
  typed : ∀ x, v = some x → Shaped rs (layout rs t) x

def Parameters (rs : List Record) (d : Proc) (live : Slot → Bool) (s : Slots) :=
  ∀ (i : Nat) a, d.args[i]? = some a → Payload rs a.ty (live a) s[i]!

theorem Payload.live (h : Shaped rs (layout rs t) x) : Payload rs t true (some x) :=
  ⟨rfl, fun _ eq => Option.some.inj eq ▸ h⟩

theorem Payload.vacant : Payload rs t false none := ⟨rfl, fun _ h => by contradiction⟩

theorem Payload.get (h : Payload rs t b v) (live : b) : ∃ x, v = some x ∧ Shaped rs (layout rs t) x := by
  obtain ⟨x, eq⟩ := Option.isSome_iff_exists.mp (h.present.trans live)
  exact ⟨x, eq, h.typed x eq⟩

theorem Payload.ofStored (present : v.isSome = b) (stored : b → ∃ x, v = some x ∧ Shaped rs (layout rs t) x) :
    Payload rs t b v := by
  refine ⟨present, ?_⟩
  rintro x rfl
  obtain ⟨_, eq, valid⟩ := stored present.symm
  exact Option.some.inj eq ▸ valid

theorem byte_layout (bytes : Ty.isByteView t) : layout rs t = .bytes := by cases t <;> first | rfl | contradiction

theorem Payload.view (p : Payload rs t b v) (live : b) (bytes : Ty.isByteView t) :
    ∃ view, v = some (.byteView view) := by
  obtain ⟨x, present, shape⟩ := p.get live
  rw [byte_layout bytes] at shape
  cases shape
  exact ⟨_, present⟩

theorem input_parameters (inputs : Inputs rs d args) : Parameters rs d Slot.live args :=
  fun i s hit => .ofStored (by rw [CallInventory.value_eq_join]; exact inputs.present i s hit)
    (inputs.stored i s hit)

theorem output_parameters (done : Outputs rs d inputs ok slots) : Parameters rs d (d.liveOnExit ok) slots :=
  fun i s hit => .ofStored (by rw [CallInventory.value_eq_join]; exact done.returned.present i s hit)
    (done.stored hit)

theorem Parameters.inputs (payload : Parameters rs d Slot.live args) (size : args.size = d.args.length) :
    Inputs rs d args :=
  ⟨size, fun i s hit => by rw [← CallInventory.value_eq_join]; exact (payload i s hit).present,
    fun i s hit => (payload i s hit).view, fun i s hit => (payload i s hit).get⟩

theorem Realizes.payload (st : Realizes g f s) (known : Holds f i b) :
    Payload g.records (g.ty i) b s[i]! :=
  ⟨st.presence known, (st.slot i).typed⟩

private theorem local_source (checked : Signature (env p d plan))
    (hit : d.locals[j]? = some slot) : slot.byteSource.isSome = slot.live ∧
      ∀ src ∈ slot.byteSource.toList, src.admitted d.args ∧ slot.ty.isByteView := by
  obtain ⟨_, _, _, _, _, _, _, slots⟩ := checked
  have past : d.args.length ≤ d.args.length + j := by omega
  have atSlot : (slot, d.args.length + j) ∈ (env p d plan).slots.toList.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simpa [env, Proc.slots, List.getElem?_append_right past, Nat.add_sub_cancel_left] using hit
  simpa [env, Nat.not_lt_of_le past] using (slots _ atSlot).2.2.2

private theorem declared_view (input : Inputs rs d args) (legal : ByteSource.admitted d.args src) :
    ∃ view, initialView args src = some view := by
  cases src with
  | literal _ => exact ⟨_, rfl⟩
  | input i =>
    cases parameter : d.args[i]? with
    | none => simp [ByteSource.admitted, parameter] at legal
    | some slot =>
      have both : slot.ty = .bytes ∧ slot.live := by simpa [ByteSource.admitted, parameter] using legal
      obtain ⟨view, eq⟩ := input.bytes i slot parameter both.1 both.2
      exact ⟨view, by simp [initialView, eq]⟩

private theorem initial_local (input : Inputs p.records q.decl args)
    (sig : Signature (env p q.decl plan)) (hit : q.decl.locals[j]? = some slot) :
    Payload p.records slot.ty slot.live (entrySlots q args)[q.decl.args.length + j]! := by
  obtain ⟨live, valid⟩ := local_source sig hit
  rw [CallInventory.value_eq_join, entrySlots, Array.getElem?_append_right (by rw [input.arity]; omega),
    input.arity, Nat.add_sub_cancel_left, Array.getElem?_map, List.getElem?_toArray, hit]
  change Payload p.records slot.ty slot.live ((slot.byteSource.bind (initialView args)).map Value.byteView)
  rw [← live]
  cases source : slot.byteSource with
  | none => exact .vacant
  | some b =>
    obtain ⟨admitted, bytes⟩ := valid b (by simp [source])
    obtain ⟨view, eq⟩ := declared_view input admitted
    simp [eq]
    exact .live (by rw [byte_layout bytes]; constructor)

private theorem initial_slot (input : Inputs p.records q.decl args)
    (sig : Signature (env p q.decl plan)) (hit : q.decl.slots[i]? = some slot) :
    Payload p.records slot.ty slot.live (entrySlots q args)[i]! := by
  by_cases parameter : i < q.decl.args.length
  · rw [Proc.slots, List.getElem?_append_left parameter] at hit
    rw [CallInventory.value_eq_join, entrySlots, Array.getElem?_append_left (by rwa [input.arity]),
      ← CallInventory.value_eq_join]
    exact input_parameters input _ _ hit
  · have after : q.decl.args.length ≤ i := by omega
    rw [Proc.slots, List.getElem?_append_right after] at hit
    simpa [Nat.add_sub_of_le after] using initial_local input sig hit

private theorem Payload.enter (h : Payload rs t b v) (roots : Option Roots) :
    Cell rs t (if b then roots.elim .live .loan else .vacant) v := by
  cases b <;> cases roots <;> exact ⟨fun _ => h.present, h.typed, fun h => by contradiction⟩

theorem initial (sig : Signature (env p q.decl plan)) (inputs : Inputs p.records q.decl args) :
    Realizes (env p q.decl plan) (Typing.entry (env p q.decl plan)) (entrySlots q args) := by
  let g := env p q.decl plan
  have size : (entrySlots q args).size = g.slots.size := by simp [g, env, entrySlots, inputs.arity, Proc.slots]
  refine ⟨by simp [Typing.entry], by simpa [Typing.entry] using size, fun i => ?_⟩
  change Cell p.records (g.ty i) (Typing.entry g)[i]! (entrySlots q args)[i]!
  by_cases bound : i < g.slots.size
  · have read : q.decl.slots[i]? = some g.slots[i] := by
      simp [g, env] at bound ⊢
    have payload := initial_slot inputs sig read
    rw [getElem!_pos (Typing.entry g) i (by simpa [Typing.entry] using bound)]
    simpa [Typing.entry, Env.ty, Env.slot, bound] using payload.enter (g.roots i)
  · rw [getElem!_neg (Typing.entry g) i (by simpa [Typing.entry] using bound),
      getElem!_neg (entrySlots q args) i (by rwa [size])]
    exact .vacant

theorem Realizes.returned (h : Realizes (env p d plan) f slots) (exit : Returns (env p d plan) f ok) :
    Parameters p.records d (d.liveOnExit ok) slots := by
  intro i s hit
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  have found : (env p d plan).slots[i]? = some s := by simpa [env, Proc.slots, List.getElem?_append_left inside] using hit
  have holds := exit (s, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using found))
  simp only [env, inside, if_true] at holds
  have payload := h.payload holds.1
  simpa only [Env.ty, Env.slot, found, Option.getD_some] using payload

end Vive.Core.Reference.Typed
