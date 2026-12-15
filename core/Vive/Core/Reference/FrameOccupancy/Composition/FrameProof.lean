-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Inventory
import Vive.Core.Reference.FrameOccupancy.Composition.Frames
import Vive.Core.Reference.FrameOccupancy.Entry

/-! Connect frame facts to the physical input, return and intermediate slots. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

theorem Matches.gathered (seen : Matches records args a s) (xs : List Nat) :
    Matches records args (gatherArgs a xs) (gatherArgs s xs) :=
  SlotRelation.gather seen xs

theorem Matches.views (seen : Matches records args a s) (views : List (Nat × ByteView))
    (typed : ∀ i ∈ views.map Prod.fst, a[i]! = Fact.bytes) :
    Matches records args a (restoreParents views s) := by
  induction views generalizing s with
  | nil => exact seen
  | cons v rest ih =>
    obtain ⟨i,view⟩ := v
    have byte := typed i List.mem_cons_self
    apply ih (s := s.set! i (some (.byteView view))) _ (fun j hit => typed j (.tail _ hit))
    exact SlotRelation.replace seen i (by rw [byte]; exact ⟨view,rfl,Resources.admits_all _⟩)

private theorem Fact.subst_holds (seen : Matches records args actuals values)
    (returned : Fact.Holds records values v f) : (f.subst actuals).Holds records args v := by
  cases f <;> try exact returned
  case input j _ => rw [returned.1]; exact seen.slot j
  case loan needs shape =>
    obtain ⟨child,rfl,typed,path⟩ := returned
    apply Fact.related typed
    intro _ collected base valid
    apply path base
    intro b mem
    obtain ⟨_,which,sources⟩ := Sources.collected collected valid mem
    cases b with
    | root i => exact fun _ hit => Fact.earlier (hit ▸ seen.slot i) which sources
    | payload i => exact fun _ hit => Fact.linked (hit ▸ seen.slot i) which base sources

theorem Matches.resume (seen : Matches records args a s) (xs : List Nat)
    (entered : Matches records args (gatherArgs a xs) values) (done : Matches records values out returned) :
    Matches records args (resume a xs out) (restoreArgs (moveArgs s xs) xs returned) :=
  SlotRelation.restoreWith (seen.clear xs) xs (fun j => Fact.subst_holds entered (done.slot j))

theorem Inputs.captured [Resources] (input : Inputs records d args) (accepted : (ByteSource.input i).admitted d.args ty) :
    ∃ v, initialView args (.input i) = some v ∧ Shaped records (layout records ty) v := by
  obtain ⟨slot,found,same,live,view⟩ := ByteSource.captured accepted
  obtain ⟨v,hv,shape⟩ := input.stored i slot found live
  rw [same] at shape view
  have held : v.isView := by
    cases ty <;> first | contradiction | cases shape; rfl
  exact ⟨v,Option.filter_eq_some.mpr ⟨(CallInventory.value_eq_join _ _).symm.trans hv,held⟩,shape⟩

theorem Inputs.bytes [Resources] (h : Inputs records d args) : ByteInputs d args := by
  intro i ty accepted
  obtain ⟨_,present,_⟩ := h.captured accepted
  simp [present]

theorem Matches.inputs (seen : Matches records args actuals values) (valid : Fits records d actuals) :
    Inputs records d values := by
  refine ⟨seen.size.symm.trans valid.1, ?_, ?_, ?_⟩
  · intro i slot atI
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    rw [← CallInventory.value_eq_join]
    exact Fact.occupied (seen.slot i) (valid.2 ⟨i,inside⟩).1
  · intro i slot atI live bytes
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    have item := seen.slot i
    rw [(valid.2 ⟨i,inside⟩).2.1 live bytes] at item
    obtain ⟨v,h,_⟩ := item
    exact ⟨v,h⟩
  · intro i slot atI live
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    exact Fact.shaped (seen.slot i) ((valid.2 ⟨i,inside⟩).2.2 live)

private theorem Inputs.shapeOf {i : Nat} (h : Inputs records d args) (read : args[i]! = some v) :
    Shaped records (layout records d.args[i]!.ty) v := by
  have bound : i < d.args.length := h.arity ▸ Ownership.inFrame read
  have found := getElem?_pos d.args i bound
  have live := h.present i _ found
  rw [←CallInventory.value_eq_join,read] at live
  obtain ⟨_,held,shape⟩ := h.stored i _ found live.symm
  rw [read] at held
  cases Option.some.inj held
  simpa only [getElem!_pos d.args i bound] using shape

theorem Matches.initial {live : Live} (inputs : Inputs records proc.decl args) (entered : Realizes live (entrySlots proc args)) :
    Matches records args (initial records proc.decl live) (entrySlots proc args) := by
  refine SlotRelation.ofWidth (by simp [Composition.initial]) entered.size_eq.symm trivial fun i inside => ?_
  rw [getElem!_pos (Composition.initial records proc.decl live) i (by simpa [Composition.initial] using inside)]
  simp only [Composition.initial,Array.getElem_mapIdx,List.getElem!_toArray,List.size_toArray]
  have atSlot := entered.present i live[i] (getElem?_pos live i inside)
  rw [← CallInventory.value_eq_join] at atSlot
  cases known : live[i].present with
  | none => trivial
  | some b =>
    have occupied := atSlot b known
    cases b with
    | false => simpa [Fact.Holds] using occupied
    | true =>
      by_cases formal : i < proc.decl.args.length <;> simp only [formal,ite_true,ite_false]
      · have same : (entrySlots proc args)[i]! = args[i]! := by
          simp only [entrySlots_value (inputs.arity.symm ▸ formal)]
        rw [same] at occupied
        obtain ⟨v,here⟩ := Option.isSome_iff_exists.mp occupied
        have shape := inputs.shapeOf here
        have carried : Fact.Holds records args (entrySlots proc args)[i]!
            (.loan [.payload i] (layout records proc.decl.args[i]!.ty)) :=
          ⟨v,same.trans here,shape,fun _ valid => valid (.payload i) (by simp) v here⟩
        split <;> first
          | exact ⟨same,v,same.trans here,shape⟩
          | exact carried
          | rw [same,here]; exact Fact.stored shape
      · have past : args.size ≤ i := by rw [inputs.arity]; omega
        have within : i < (entrySlots proc args).size := entered.size_eq.symm ▸ inside
        have valid : i - args.size < proc.decl.locals.length := by
          simp only [entrySlots,Array.size_append,Array.size_map,List.size_toArray] at within
          omega
        let s := proc.decl.locals[i-args.size]
        have actual : (entrySlots proc args)[i]! = initialLocal args s :=
          entrySlots_local_value past (getElem?_pos proc.decl.locals _ valid)
        rw [actual,initialLocal] at occupied ⊢
        rw [←inputs.arity, getElem!_pos proc.decl.locals _ valid]
        cases src : s.byteSource with
        | none => simp [src] at occupied
        | some b =>
          cases b with
          | literal => exact ⟨_,rfl,Resources.admits_all _⟩
          | input j =>
            simp only [src,Option.bind] at occupied
            obtain ⟨v,got⟩ := Option.isSome_iff_exists.mp occupied
            have here := (CallInventory.value_eq_join args j).trans (Option.filter_eq_some.mp got).1
            simpa [s,src,got] using Fact.stored (inputs.shapeOf here)

private theorem occupancy (slot : Slot) (i : Nat) (roots : List Nat) :
    (occupied records d slot i roots).kind = some (layout records slot.ty) ∧
    (occupied records d slot i roots).present = some true := by
  have store (k : Layout) : (Fact.store k).kind = some k := by cases k <;> rfl
  cases roots <;> simp only [occupied,apply_ite Fact.kind,apply_ite Fact.present,store,Fact.store_present]
  all_goals simp only [Fact.kind,Fact.present,ite_self,and_self]

private theorem outputs_eq (records : List Record) (d : Proc) (ok : Bool) :
    outputs records d ok = d.args.toArray.mapIdx (fun i arg => result records d i arg (d.liveOnExit ok arg)) ++
      d.locals.toArray.map (localOutput records) := rfl

theorem Outputs.ofFormals (empty : d.locals = []) (size : slots.size = d.args.length)
    (formals : ∀ (i : Nat) a, d.args[i]? = some a → (result records d i a (d.liveOnExit ok a)).Holds records args slots[i]!) :
    Outputs records d args ok slots := by
  refine SlotRelation.ofWidth (by simp [outputs_eq,empty]) size trivial fun i inside => ?_
  rw [getElem!_pos (outputs records d ok) i (by simpa [outputs_eq,empty] using inside)]
  simpa [outputs_eq,empty,inside] using formals i _ (getElem?_pos d.args i inside)

theorem Outputs.formal (done : Outputs records d args ok slots) (found : d.args[i]? = some a) :
    (result records d i a (d.liveOnExit ok a)).Holds records args slots[i]! := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have seen := done.slot i
  rw [getElem!_pos (outputs records d ok) i (by simp [outputs_eq]; omega)] at seen
  simpa [outputs_eq,inside] using seen

theorem Outputs.stored {i : Nat} (done : Outputs records d args ok slots) (found : d.args[i]? = some a)
    (retained : d.liveOnExit ok a = true) :
    ∃ v, slots[i]! = some v ∧ Shaped records (layout records a.ty) v := by
  have seen := done.formal found
  simp only [result,retained,if_true] at seen
  exact Fact.shaped seen (.inr (occupancy a i _).1)

private theorem Outputs.single {i : Nat} (done : Outputs records d args ok slots) (found : d.args[i]? = some a)
    (retained : d.liveOnExit ok a = true) (named : a.exactRoot? = some name) (root : slotIndex d name = .ok j)
    (loan : sharedLoan a || carries d a j) (input : Anchored d args j) :
    ∃ v, slots[i]! = some v ∧ Shaped records (layout records a.ty) v ∧ Attached args[j]! v := by
  by_cases free : plain records (layout records a.ty) = true
  · obtain ⟨_,here,typed⟩ := done.stored found retained
    exact ⟨_,here,typed,typed.plain free⟩
  obtain ⟨o,origins,exact_⟩ := Option.bind_eq_some.mp named
  cases o <;> try contradiction
  cases exact_
  have seen := done.formal found
  simp [result,retained,origins,LoanOrigin.roots,Slot.exactRoot?,LoanOrigin.exact?,root,Except.toOption] at seen
  simp only [occupied,List.isEmpty_nil,Bool.true_and,Bool.eq_false_iff.mpr free,Bool.not_false,
    Bool.and_true,loan,if_true,List.flatMap_singleton] at seen
  obtain ⟨v,here,typed,bound⟩ := seen
  exact ⟨v,here,typed,bound _ input.sources⟩

/-- Projected fields can pass through nested anchored products and
    variants. The declaration selects the incoming source and any
    already-formed aggregates that must belong to that source. -/
theorem Outputs.aggregateOrigin {i : Nat} (done : Outputs records d args ok slots)
    (found : d.args[i]? = some a) (kind : a.ty = .named n ts) (retained : d.liveOnExit ok a = true)
    (named : a.exactRoot? = some name) (rootIndex : slotIndex d name = .ok j)
    (descriptor : carries d a j = true) (input : Anchored d args j) :
    ∃ v, slots[i]! = some v ∧ Shaped records (layout records a.ty) v ∧ Attached args[j]! v :=
  done.single found retained named rootIndex (by simp [sharedLoan,kind,descriptor]) input

theorem Outputs.sliceOrigin {i : Nat} (done : Outputs records d args ok slots)
    (found : d.args[i]? = some a) (kind : a.ty = .slice t) (retained : d.liveOnExit ok a = true)
    (named : a.exactRoot? = some name) (rootIndex : slotIndex d name = .ok j) (input : Anchored d args j) :
    ∃ parent xs lo hi, args[j]! = some parent ∧ slots[i]! = some (.slice xs lo hi) ∧
      Projection parent (.slice xs lo hi) ∧ lo ≤ hi ∧ hi ≤ xs.size := by
  obtain ⟨_,output,typed,link⟩ := done.single found retained named rootIndex (by simp [sharedLoan,kind]) input
  rw [kind] at typed
  cases typed with
  | slice _ bounds =>
    obtain ⟨parent,source,path⟩ := link.path rfl
    exact ⟨parent,_,_,_,source,output,path,bounds⟩

/-- No owning occurrence can be left in a returned local. -/
theorem Outputs.free (done : Outputs records d args ok slots) (a : Ownership.Asset)
    (past : d.args.length ≤ i) : a.slot slots[i]! = 0 := by
  by_cases inside : i < slots.size
  · apply Ownership.omitted a (done.slot i)
    have here : i < (outputs records d ok).size := by rw [done.size]; exact inside
    rw [getElem!_pos _ i here]
    simp only [outputs_eq,Array.getElem_append,Array.size_mapIdx,List.size_toArray,dif_neg (Nat.not_lt_of_le past),Array.getElem_map]
    simp only [localOutput]
    split
    · rename_i valid; exact (Bool.and_eq_true_iff.mp valid).2
    · rfl
  · rw [getElem!_neg slots i inside]; rfl

theorem Outputs.kept {i : Nat} (done : Outputs records d args ok slots) (found : d.args[i]? = some a)
    (loan : sharedLoan a) (free : a.origins = none) (live : a.live) (kept : d.liveOnExit ok a) :
    slots[i]! = args[i]! := by
  have seen := done.formal found
  simp only [result,occupied,loan,free,Option.bind_none,Option.getD_none,live,kept,if_true] at seen
  exact seen.1

theorem Outputs.returned (done : Outputs records d args ok slots) : Returned d args ok slots := by
  constructor
  · simpa [outputs_eq,Proc.slots] using done.size.symm
  · intro i a found
    rw [← CallInventory.value_eq_join]
    refine Fact.occupied (done.formal found) ?_
    cases live : d.liveOnExit ok a <;> simp [result,live,occupancy]; rfl
  · intro j s found ordinary literal
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp found
    have seen := done.slot (d.args.length + j)
    rw [getElem!_pos (outputs records d ok) _ (by simp [outputs_eq,inside])] at seen
    simpa [outputs_eq,localOutput,Nat.add_sub_cancel_left,eq,ordinary,literal,Fact.Holds,CallInventory.value_eq_join] using seen
  case preserved | slice =>
    intro i a t found kind noRoot live retained
    simpa only [CallInventory.value_eq_join] using done.kept found (by simp [sharedLoan,kind]) noRoot live retained
  · intro i a t name j found refType named rootIndex retained input
    obtain ⟨_,output,typed,link⟩ := done.single found retained named rootIndex (by simp [sharedLoan,refType]) input
    rw [refType] at typed
    cases typed
    obtain ⟨root,source,path⟩ := link.path rfl
    exact ⟨root,_,(CallInventory.value_eq_join args j).symm.trans source,
      (CallInventory.value_eq_join slots i).symm.trans output,path⟩

theorem Matches.realizes (seen : Matches records args (observed records d s) slots) : Realizes s slots := by
  refine ⟨by simpa [observed,observedWith] using seen.size, ?_⟩
  intro i state found b known
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp found
  rw [← CallInventory.value_eq_join]
  refine Fact.occupied (seen.slot i) ?_
  rw [getElem!_pos (observed records d s) i (by simp [observed,observedWith,inside])]
  cases b <;> simp [observed,observedWith, known, occupancy]; rfl

/-- An ambiguous occupancy can still describe a definite storage type.
    This holds at internal PCs, not just when a procedure returns. -/
theorem Matches.typedSlot {i : Nat} {value : Value} (seen : Matches records args (observed records d s) slots)
    (held : slots[i]! = some value) : Shaped records (layout records (slotAt d i).ty) value := by
  have inside : i < (observed records d s).size := seen.size ▸ Ownership.inFrame held
  have room : i < s.size := by simpa [observed,observedWith] using inside
  have here := seen.slot i
  rw [getElem!_pos (observed records d s) i inside,held] at here
  simp only [observed,observedWith,Array.getElem_mapIdx,Ordinals.ofArray,indexedSlot] at here
  cases state : s[i].present <;> simp only [state] at here
  · split at here <;> first | contradiction | exact here _ rfl
  · rename_i b
    cases b
    · contradiction
    · obtain ⟨x,eq,typed⟩ := Fact.shaped here (.inr (occupancy (slotAt d i) i _).1)
      cases eq
      exact typed

end Vive.Core.Reference.FrameOccupancy.Composition
