import Vive.Values.RangeBounds
import Vive.Values.ReferenceFacts

namespace Vive.Values.Range
open Reference

def word (s : Slots) (i : Nat) : Nat := ((readArg s (.reg i)).toOption.getD 0).toNat

/-- With no word storage representation this observation carries no restriction
    on a word limit. An actual successful word read supplies the precise extent. -/
def extent (s : Slots) (i : Nat) : Nat := ((readWords s i).toOption.map (·.size)).getD (2^64)

def project (r : Rule) (s : Slots) : State := ⟨extent s r.storage,word s r.index,word s r.limit⟩

private theorem word_eq {s t : Slots} (same : s[i]? = t[i]?) : word s i = word t i := by
  simp [word,readArg,liveAt,same]

private theorem extent_eq {s t : Slots} (same : s[i]? = t[i]?) : extent s i = extent t i := by
  simp [extent,readWords,liveAt,same]

private theorem writes {r : Rule} {args : List Nat} (same : ∀ j, j ∉ args → t[j]? = s[j]?) :
    (r.writes args).permits (project r s) (project r t) := by
  refine ⟨fun h => extent_eq (same _ ?_),fun h => word_eq (same _ ?_),fun h => word_eq (same _ ?_),?_,?_⟩
  all_goals simp_all [Rule.writes,List.contains_iff_mem]

private theorem set_other {s : Slots} (d : Nat) (v : Option Value) :
    ∀ j, j ∉ [d] → (s.set! d v)[j]? = s[j]? := by
  intro j h
  have ne : d ≠ j := Ne.symm (by simpa using h)
  simp [Array.set!_eq_setIfInBounds,ne]

private theorem moved_other (slots : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (moveArgs slots args)[j]? = slots[j]? := by
  induction args generalizing slots with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons,not_or] at outside
    change (moveArgs (slots.set! a none) rest)[j]? = slots[j]?
    rw [ih _ outside.2]
    simp [Array.set!_eq_setIfInBounds, Ne.symm outside.1]

private theorem restored_other (slots returned : Slots) (pairs : List (Nat × Nat))
    (outside : ∀ p ∈ pairs, p.1 ≠ j) :
    (pairs.foldl (fun (s : Slots) (i,k) => s.set! i returned[k]!) slots)[j]? = slots[j]? := by
  induction pairs generalizing slots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x h => outside x (List.mem_cons_of_mem _ h))]
    obtain ⟨i,k⟩ := p
    have ne := outside (i,k) (by simp)
    simpa [Array.set!_eq_setIfInBounds] using
      (Array.getElem?_setIfInBounds_ne (xs := slots) (a := returned[k]!) ne)

/-- Actual values returned by a callee are arbitrary. Only its passed slots can
    change caller observations after a successful or a refused call. -/
theorem call_other (slots returned : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (restoreArgs (moveArgs slots args) args returned)[j]? = slots[j]? := by
  rw [restoreArgs, restored_other, moved_other _ _ _ outside]
  intro p h eq
  apply outside
  rw [← eq]
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

private theorem bind_ok {v : Result α} {f : α → Result β} (h : (v >>= f) = .ok y) :
    ∃ x, v = .ok x ∧ f x = .ok y := by
  cases v with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩


private theorem seen (h : readArg s (.reg i) = .ok v) : word s i = v.toNat := by
  simp [word,h,Except.toOption]

private theorem compare_permits (r : Rule) (fn : Cmp) (a b : Arg)
    (left : readArg s a = .ok l) (right : readArg s b = .ok v) :
    (r.effect (fn.eval l v) (.cmp fn a b)).permits (project r s) (project r s) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,by simp [Rule.effect,writtenSlots,Rule.writes]⟩
  intro test
  change r.comparison fn a b (fn.eval l v) = true at test
  cases h : fn.eval l v <;> rw [h] at test <;> cases fn <;> cases a <;> cases b <;>
    simp [Rule.comparison] at test
  all_goals
    obtain ⟨rfl,rfl⟩ := test
    simp [project,seen left,seen right, Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] at h ⊢
    omega

private theorem set_word_le {s : Slots} (d : Nat) (w : UInt64) :
    word (s.set! d (some (.word w))) d ≤ w.toNat := by
  by_cases hd : d < s.size
  · simp [word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd,
      bind,Except.bind,pure,Except.pure,Except.toOption]
  · simp [word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,hd,
      bind,Except.bind,pure,Except.pure,Except.toOption]

private theorem measured_le (raw : readLength s m source = .ok n) : n.toUInt64.toNat ≤ extent s source := by
  cases loaded : readWords s source with
  | error =>
    simp only [extent,loaded,Except.toOption,Option.map_none,Option.getD_none]
    exact Nat.le_of_lt (UInt64.toNat_lt _)
  | ok xs =>
    have same := readLength_of_readWords (m := m) loaded
    rw [raw] at same
    have len := Except.ok.inj same
    simp only [extent,loaded,Except.toOption,Option.map_some,Option.getD_some]
    change n.toUInt64.toNat ≤ xs.size
    rw [← len]
    exact Nat.mod_le ..

private theorem cleared : ({} : Effect).permits s t := by simp [Effect.permits]

private theorem owner_extent {s : Slots} (h : liveAt s i = .ok (.owner ownerId cells)) :
    extent s i = cells.size := by
  simp [extent,readWords,h,bind,Except.bind,pure,Except.pure,Except.toOption,Array.toSubarray,Subarray.size]

private theorem store_length (stored : liveAt s d = .ok (.owner ownerId cells)) (j : Nat) :
    extent (s.set! d (some (.owner ownerId (cells.set! k v)))) j = extent s j := by
  by_cases same : j = d
  · subst j
    have hd : d < s.size := by
      by_cases h : d < s.size
      · exact h
      · simp [liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt h)] at stored
    have updated : liveAt (s.set! d (some (.owner ownerId (cells.set! k v)))) d = .ok (.owner ownerId (cells.set! k v)) := by
      simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd]
    rw [owner_extent updated,owner_extent stored]
    simp [Array.set!_eq_setIfInBounds]
  · exact extent_eq (set_other d _ j (by simpa using same))

private theorem set_pair_other {s : Slots} (a b : Nat) (v w : Option Value) :
    ∀ j, j ∉ [a,b] → ((s.set! a v).set! b w)[j]? = s[j]? := by
  intro j outside
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at outside
  rw [set_other b w j (by simpa using outside.2),set_other a v j (by simpa using outside.1)]

/-- The listed writes cover the real reference update, including occupancy.
    On a modeled refusal, the list may be smaller than on success. -/
theorem reference_writes {s : Slots} (raw : runOp policy s m op = .ok out)
    (known : writtenSlots out.ok op = some changed) :
    ∀ i, i ∉ changed → out.slots[i]? = s[i]? := by
  cases op <;> try contradiction
  case set d a =>
    obtain ⟨v,_,done⟩ := bind_ok raw
    cases done; cases known; exact set_other d _
  case bin fn d a b =>
    obtain ⟨v,_,next⟩ := bind_ok raw
    obtain ⟨w,_,done⟩ := bind_ok next
    cases done; cases known; exact set_other d _
  case divmod q rem a b =>
    obtain ⟨v,_,next⟩ := bind_ok raw
    obtain ⟨w,_,done⟩ := bind_ok next
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact set_pair_other q rem _ _
  case cmp fn a b =>
    obtain ⟨v,_,next⟩ := bind_ok raw
    obtain ⟨w,_,done⟩ := bind_ok next
    cases done; exact fun _ _ => rfl
  case lookup d table =>
    obtain ⟨v,_,done⟩ := bind_ok raw
    cases found : table.words[v.toNat]? <;> simp [found,pure,Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case select fn d a b yes no =>
    obtain ⟨v,_,next⟩ := bind_ok raw
    obtain ⟨w,_,next⟩ := bind_ok next
    obtain ⟨k,_,done⟩ := bind_ok next
    cases done; cases known; exact set_other d _
  case move src dst =>
    obtain ⟨v,_,done⟩ := bind_ok raw
    cases done; cases known; exact set_pair_other src dst _ _
  case drop d =>
    obtain ⟨v,_,done⟩ := bind_ok raw
    cases done; cases known; exact set_other d _
  case load d src a =>
    obtain ⟨cells,_,next⟩ := bind_ok raw
    obtain ⟨v,_,done⟩ := bind_ok next
    cases found : cells[v.toNat]? <;> simp [found,pure,Except.pure] at done <;> subst out <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case store d idx arg =>
    obtain ⟨v,_,next⟩ := bind_ok raw
    cases v <;> try contradiction
    obtain ⟨i,_,next⟩ := bind_ok next
    obtain ⟨w,_,done⟩ := bind_ok next
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact set_other d _
  case len d src =>
    obtain ⟨n,_,done⟩ := bind_ok raw
    cases done; cases known; exact set_other d _

private theorem run_permits (r : Rule) (raw : runOp policy s m op = .ok out) :
    (r.effect out.ok op).permits (project r s) (project r out.slots) := by
  have ordinary : (((writtenSlots out.ok op).map r.writes).getD ({} : Effect)).permits
      (project r s) (project r out.slots) := by
    cases known : writtenSlots out.ok op with
    | none => exact cleared
    | some changed => exact writes (reference_writes raw known)
  cases op <;> try exact ordinary
  case cmp fn a b =>
    obtain ⟨v,left,next⟩ := bind_ok raw
    obtain ⟨w,right,done⟩ := bind_ok next
    cases done
    exact compare_permits r fn a b left right
  case store dst idx value =>
    obtain ⟨v,stored,next⟩ := bind_ok raw
    cases v <;> try contradiction
    obtain ⟨i,_,next⟩ := bind_ok next
    obtain ⟨w,_,done⟩ := bind_ok next
    split at done <;> cases done
    · simp [Rule.effect,writtenSlots,Rule.writes,Effect.permits]
    · obtain ⟨_,idx,lim,test,len⟩ := writes (r := r) (set_other (s := s) dst _)
      exact ⟨fun _ => store_length stored _,idx,lim,test,len⟩
  case len d src =>
    obtain ⟨n,read,done⟩ := bind_ok raw
    cases done
    obtain ⟨len,idx,lim,other,_⟩ := writes (r := r) (set_other (s := s) d (some (.word n.toUInt64)))
    refine ⟨len,idx,lim,other,?_⟩
    intro used
    simp only [Rule.effect,writtenSlots,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at used
    obtain ⟨⟨hd,hs⟩,ne⟩ := used
    change word _ r.limit ≤ extent _ r.storage
    rw [← hd,← hs,extent_eq (set_other (s := s) d _ src (by simpa using Ne.symm ne))]
    exact Nat.le_trans (set_word_le d _) (measured_le read)

/-- Intraprocedural observations of the actual value machine. A returning call
    can supply any callee slots on either exit. The restoration is exactly the
    reference interpreter's ordered writes into the saved frame. A failed
    window preflight leaves the whole frame untouched; a fault unwinds it. -/
inductive RawStep (proc : CheckedProc) (policy : RunPolicy) : Nat → Slots → Nat → Slots → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : RawStep proc policy pc s dst s
  | op (atPC : proc.code[pc]? = some (.step instr yes no))
      (executed : runOp policy s m instr = .ok out) :
      RawStep proc policy pc s (if out.ok then yes else no) out.slots
  | windowRefused (atPC : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no)) :
      RawStep proc policy pc s no s
  | call (atPC : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (ok : Bool) (returned : Slots) :
      RawStep proc policy pc s (if ok then yes else no) (restoreArgs (moveArgs s args) args returned)

private theorem step_edge {r : Rule} (atPC : proc.code[pc]? = some (.step op yes no))
    (permits : (r.effect ok op).permits s t) :
    Step (r.graph proc) pc s (if ok then yes else no) t := by
  refine ⟨_,?_,permits⟩
  cases ok <;> simp [Rule.graph,atPC,Rule.edges]

private theorem project_visit (r : Rule) (v : Optimize.Visit (RawStep proc policy) start pc s) :
    Optimize.Visit (Step (r.graph proc)) (project r start) pc (project r s) := by
  induction v with
  | entry => exact .entry
  | next _ edge prior =>
    apply Optimize.Visit.next prior
    cases edge with
    | jump atPC =>
      refine ⟨r.writes [],?_,writes (fun _ _ => rfl)⟩
      simp [Rule.graph,atPC,Rule.edges]
    | op atPC executed => exact step_edge atPC (run_permits r executed)
    | windowRefused atPC => exact step_edge (ok := false) atPC (writes (fun _ _ => rfl))
    | call atPC ok returned =>
      apply step_edge atPC
      exact writes (call_other _ returned _)

private theorem cert_read {c : Certificate proc gated}
    (entry : gated = true → word start c.rule.limit ≤ extent start c.rule.storage)
    (trace : Optimize.Visit (RawStep proc policy) start pc s) (hit : c.admits pc owner idx = true)
    (index : readArg s idx = .ok v) : v.toNat < extent s owner := by
  have safe := c.in_bounds entry (project_visit c.rule trace) hit
  obtain ⟨o,tag⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1
  have same := beq_iff_eq.mp o
  cases idx with
  | lit => contradiction
  | reg i =>
    have sameIndex : i = c.rule.index := beq_iff_eq.mp tag
    subst i
    change word s c.rule.index < extent s c.rule.storage at safe
    simpa only [seen index,same] using safe

def Plan.guardsHold (p : Plan proc) (s : Slots) := ∀ g ∈ p.guards, word s g.2 ≤ extent s g.1

theorem Plan.reference_bound {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Optimize.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (index : readArg s idx = .ok v) : v.toNat < extent s owner := by
  rcases Bool.or_eq_true_iff.mp hit with known | version
  · obtain ⟨c,_,allowed⟩ := List.any_eq_true.mp known
    exact cert_read (by simp) trace allowed index
  · obtain ⟨isHot,guarded⟩ := Bool.and_eq_true_iff.mp version
    obtain ⟨c,member,allowed⟩ := List.any_eq_true.mp guarded
    apply cert_read _ trace allowed index
    intro _
    apply gate isHot (c.rule.storage,c.rule.limit)
    exact p.contains_guard member

theorem Plan.reference_load {p : Plan proc} (gate : hot = true → p.guardsHold start)
    (trace : Optimize.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : readWords s owner = .ok xs) (index : readArg s idx = .ok v) (d : Nat) :
    ∃ w, xs[v.toNat]? = some w ∧ runOp policy s m (.load d owner idx) =
      .ok ⟨true,s.set! d (some (.word w)),m⟩ := by
  have bound := p.reference_bound gate trace hit index
  simp [extent,view,Except.toOption] at bound
  have cell := getElem?_pos xs v.toNat bound
  exact ⟨_,cell,by simp [runOp,view,index,cell,bind,Except.bind,pure,Except.pure]⟩

theorem Plan.reference_store {p : Plan proc} {ownerId : Nat} (gate : hot = true → p.guardsHold start)
    (trace : Optimize.Visit (RawStep proc policy) start pc s) (hit : p.admits hot pc owner idx = true)
    (view : liveAt s owner = .ok (.owner ownerId cells)) (index : readArg s idx = .ok v)
    (value : readArg s a = .ok w) :
    runOp policy s m (.store owner idx a) = .ok ⟨true,s.set! owner (some (.owner ownerId (cells.set! v.toNat w))),m⟩ := by
  have bound := p.reference_bound gate trace hit index
  simp [extent,readWords,view,bind,Except.bind,pure,Except.pure,Except.toOption,Array.toSubarray,Subarray.size] at bound
  simp [runOp,view,index,value,bound,bind,Except.bind,pure,Except.pure]

end Vive.Values.Range
