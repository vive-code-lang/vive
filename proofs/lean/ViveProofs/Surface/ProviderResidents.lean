-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Residents
import ViveProofs.Surface.ProviderInputs

/-! Trace each resident producer and anchored operation
    through the selected Core declarations and the caller’s input slots. -/
namespace ViveProofs.Surface.ProviderResidents
open Vive.Surface
open Provider

def Anchored (c : Catalog) (parent item : Vive.Core.Ty) : Prop :=
  ∃ name args n root view,
    item = .named name args ∧ c.findNominal name = .ok n ∧
    n.anchor = some root ∧ n.anchorView? = some view ∧
    n.resource = false ∧ n.hostOwned = false ∧ n.constructible = false ∧
    n.pairedRoots? = none ∧ n.alternatives = [] ∧
    args.length = n.params.length ∧ (∀ t ∈ args, t = .word) ∧
    root.subst (n.params.zip args) = parent ∧ view.subst (n.params.zip args) = .ref parent

theorem anchor_targets (valid : anchored c parent item = true) : Anchored c parent item := by
  unfold anchored at valid
  split at valid
  · next name args =>
    split at valid
    · next n found =>
      split at valid
      · next root owns =>
        split at valid
        · next view borrows =>
          exact ⟨name,args,n,root,view,rfl,found,owns,borrows,by simpa [Id.run,and_assoc] using valid⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

def Carries (c : Catalog) (parent item : Vive.Core.Ty) : ResidentKind → Prop
  | .anchored => Anchored c parent item
  | .word => item = .ref .word

/-- A direct loan names exactly one parent, with
    neither a choice of parents nor a second parent. -/
def Direct (item parent : Formal) :=
  item.loanFrom = some parent.name ∧ item.loanFromAny? = none ∧ item.pairedFrom? = none

/-- Exactly one vacant output and one live parent reference. The output
    carries only that parent's loan, and exists only on success. -/
def Loan (c : Catalog) (env : TypeEnv) (owners : Owners) (sig : FunctionType)
    (role : String) (info : ResidentRole) (plan : CallPlan) : Prop :=
  ∃ name carrier item out reference ref,
    sig.params[info.parentInput]? = some (name,info.parent) ∧
    sig.modes[info.parentInput]? = some .view ∧ physical env owners info.parent = .ok carrier ∧
    liveSlots plan.formals (.ref carrier) = #[(reference,ref)] ∧
    vacantSlots plan.formals = #[(item,out)] ∧
    (reference.ok = true ∧ reference.err = true ∧ hasLoan reference = false) ∧
    Carries c carrier item.ty info.kind ∧
    item.ok = true ∧ item.err = false ∧ Direct item reference ∧
    info.carrier = item.ty.spelling ∧
    plan.resident = some ⟨role,info.parentInput,ref,out⟩ ∧
    plan.inputs[info.parentInput]? = some ref ∧
    plan.ownerViews = #[ref] ∧ plan.ok.outputs = #[out]

private abbrev Arg := ProviderInputs.Arg
private abbrev Actuals := MProd (Array Arg) (Array Nat)

private theorem accumulate {wanted : Arg} {slot : Nat}
    {step : α × Nat → Actuals → Except String (ForInStep Actuals)}
    (one : ∀ row before next, step row before = .ok next →
      ∃ a views, next = .yield ⟨before.fst.push a,views⟩ ∧ (row.2 = slot → a = wanted))
    (xs : List α) (acc : Actuals) (known : slot < acc.fst.size → acc.fst[slot]? = some wanted)
    (hit : forIn (xs.zipIdx acc.fst.size) acc step = .ok out) :
    slot < acc.fst.size + xs.length → out.fst[slot]? = some wanted := by
  induction xs generalizing acc with
  | nil => cases hit; simpa using known
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.forIn_cons] at hit
    obtain ⟨move,taken,rest⟩ := except_bind_ok_iff.mp hit
    obtain ⟨a,views,rfl,same⟩ := one _ _ _ taken
    let next : Actuals := ⟨acc.fst.push a,views⟩
    have ok : slot < next.fst.size → next.fst[slot]? = some wanted := by
      intro lt
      by_cases old : slot < acc.fst.size
      · simpa [next,Array.getElem?_push,old,Nat.ne_of_lt old] using known old
      · have eq : slot = acc.fst.size := by simp [next] at lt; omega
        simp [next,eq,same eq.symm]
    intro lt
    apply ih next ok
    · simpa [next] using rest
    · simp [next] at *; omega

private theorem argument {ps : Array (String × Ty)} {wanted : Arg} {slot : Nat}
    {step : ((String × Ty) × Nat) → Actuals → Except String (ForInStep Actuals)}
    (hit : forIn ps.zipIdx (⟨#[],#[]⟩ : Actuals) step = .ok out) (at_ : ps[slot]? = some param)
    (one : ∀ row before next, step row before = .ok next →
      ∃ a views, next = .yield ⟨before.fst.push a,views⟩ ∧ (row.2 = slot → a = wanted)) :
    out.fst[slot]? = some wanted := by
  rw [←Array.forIn_toList,Array.toList_zipIdx] at hit
  exact accumulate one ps.toList ⟨#[],#[]⟩ (by simp) hit (by simpa using (Array.getElem?_eq_some_iff.mp at_).1)

theorem requireSlot_iff {xs : Array α} : requireSlot xs why = .ok x ↔ xs = #[x] := by
  by_cases size : xs.size = 1
  · obtain ⟨y,rfl⟩ := Array.size_eq_one_iff.mp size
    simp [requireSlot]
  · have ne : xs ≠ #[x] := by rintro rfl; contradiction
    simp [requireSlot,size,ne]

private theorem pass {p : Prop} [Decidable p] {k : Except String α}
    (hit : (if p then k else Except.error why) = .ok r) : p ∧ k = .ok r := by
  split at hit
  · exact ⟨by assumption,hit⟩
  · contradiction

private theorem require_mem {xs : Array α} (hit : requireSlot xs why = .ok x) : x ∈ xs := by
  rw [requireSlot_iff.mp hit]; simp

private theorem as_mode (mode : Option ParamMode) (v : ParamMode) (test : (mode == some v) = true) :
    mode = some v := by
  cases mode with
  | none => contradiction
  | some mode => cases mode <;> cases v <;> first | rfl | contradiction

private theorem held {fs : Array Formal} (live : ProviderInputs.Live fs i f)
    (anchor : Bool) (carrier : Vive.Core.Ty)
    (parent : anchor = true → fs.all (fun t => !t.entry || (t.ok && t.err && !hasLoan t)) = true)
    (raw : (!anchor && !fs.all (fun t => !t.entry || (t.ok && t.err && !hasLoan t &&
      (t.ty == .ref carrier || t.ty == .word || t.ty == .ref .word)))) ≠ true) :
    f.ok = true ∧ f.err = true ∧ hasLoan f = false := by
  have present := Array.mem_of_getElem? live.1
  cases anchor with
  | true => simpa [live.2,and_assoc] using Array.all_eq_true_iff_forall_mem.mp (parent rfl) f present
  | false =>
    simp only [Bool.not_false,Bool.true_and,←Bool.eq_false_iff,Bool.not_eq_false'] at raw
    have flags := Array.all_eq_true_iff_forall_mem.mp raw f present
    simp [live.2,and_assoc] at flags
    exact ⟨flags.1,flags.2.1,flags.2.2.1⟩

/-- The admitted plan borrows the exact parent at the declared caller position. -/
theorem producer (unique : ProviderInputs.Unique plan.formals)
    (hit : acquire c env owners role d fn sig bad prior = .ok (some (info,plan))) :
    (∃ proc, c.target d fn.body = .ok (plan.callee,proc) ∧ plan.formals = proc.formals.toArray) ∧
    Loan c env owners sig role.name.text info plan := by
  unfold acquire at hit
  obtain ⟨⟨⟨name,parent⟩,slot⟩,unambiguous,hit⟩ := except_bind_ok_iff.mp hit
  dsimp only at hit
  simp only [pure_bind,refused_bind] at hit
  obtain ⟨view,hit⟩ := pass hit
  obtain ⟨_,_,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨carrier,physical,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨⟨callee,proc⟩,target,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨⟨item,out⟩,vacant,hit⟩ := except_bind_ok_iff.mp hit
  dsimp only at vacant hit
  by_cases anchor : anchored c carrier item.ty = true
  case' pos =>
    rw [if_pos anchor] at hit
    obtain ⟨_,hit⟩ := pass hit
    obtain ⟨_,hit⟩ := pass hit
    obtain ⟨retained,hit⟩ := pass hit
  case' neg =>
    rw [if_neg anchor] at hit
    by_cases visible : role.isPublic = true
    case pos => rw [if_pos visible] at hit; cases hit
    case' neg =>
      rw [if_neg visible] at hit
      obtain ⟨_,hit⟩ := pass hit
      obtain ⟨_,hit⟩ := pass hit
  all_goals
    obtain ⟨⟨reference,ref⟩,incoming,hit⟩ := except_bind_ok_iff.mp hit
    dsimp only at hit
    obtain ⟨paired,hit⟩ := pass hit
    split at hit
    · cases hit
    · next extra =>
      obtain ⟨actuals,args,hit⟩ := except_bind_ok_iff.mp hit
      obtain ⟨err,refusal,hit⟩ := except_bind_ok_iff.mp hit
      obtain ⟨inputs,bound,hit⟩ := except_bind_ok_iff.mp hit
      have chosen := require_mem unambiguous
      have param := Array.mk_mem_zipIdx_iff_getElem?.mp (Array.mem_of_mem_filter chosen)
      have requested : actuals.fst[slot]? = some (reference.name,reference.ty) := by
        apply argument args param
        rintro ⟨⟨n,t⟩,j⟩ ⟨xs,views⟩ move read
        dsimp only at read
        by_cases same : j = slot
        · simp only [beq_iff_eq,same,↓reduceIte] at read
          cases read
          exact ⟨_,_,rfl,fun _ => rfl⟩
        · simp only [beq_iff_eq,same,↓reduceIte] at read
          repeat' first
            | split at read
            | cases read <;> exact ⟨_,_,rfl,fun h => (same h).elim⟩
      have live := ((ProviderInputs.selected _).mp (require_mem incoming)).1
      have keeps := held live (anchored c carrier item.ty) carrier (by
        intro anchor_
        first | assumption | exact (anchor anchor_).elim) extra
      cases prior <;> dsimp only at hit
      case' some =>
        first
        | cases hit
        | obtain ⟨_,hit⟩ := pass hit
          obtain ⟨_,hit⟩ := pass hit
      all_goals
        cases hit
        have mapped := ((ProviderInputs.bind_iff unique).mp bound).slot unique live requested
        have mode := as_mode _ _ (Bool.and_eq_true_iff.mp view).2
        simp [lentBy,and_assoc] at paired
        obtain ⟨ok,vacantErr,from_,any_,pair_,kind⟩ := paired
        refine ⟨⟨proc,target,rfl⟩,name,carrier,item,out,reference,ref,param,mode,physical,
          requireSlot_iff.mp incoming,requireSlot_iff.mp vacant,keeps,?_,ok,vacantErr,⟨from_,any_,pair_⟩,
          rfl,rfl,mapped,rfl,rfl⟩
        first
        | exact anchor_targets anchor
        | exact kind.resolve_left anchor

/-! ## Operations on an anchored resident -/

def ReadableWord (item parent : Formal) :=
  (item.ty = .word ∧ hasLoan item = false) ∨ (item.ty = .ref .word ∧ Direct item parent)

def SelectedRole (env : TypeEnv) (sig : FunctionType) (k : Nat) (role : ResidentRole) :=
  ∃ name n : String, sig.params[k]? = some (name,.named n) ∧ env.residents[n]? = some role ∧
    role.kind = .anchored

/-- Caller positions and Core slots can have different orders. -/
def Operation (env : TypeEnv) (owners : Owners) (sig : FunctionType) (plan : CallPlan) :=
  ∃ (k : Nat) (role : ResidentRole) (carrier : Vive.Core.Ty)
      (reference held item : Formal) (ref resident out : Nat),
    sig.params.size = 2 ∧ SelectedRole env sig k role ∧
    (sig.params[1-k]?).map Prod.snd = some role.parent ∧
    sig.modes[1-k]? = some .view ∧ sig.modes[k]? = some .edit ∧
    physical env owners role.parent = .ok carrier ∧
    liveSlots plan.formals (.ref carrier) = #[(reference,ref)] ∧
    ProviderInputs.Live plan.formals resident held ∧ held.ty.spelling = role.carrier ∧
    plan.inputs[1-k]? = some ref ∧ plan.ownerViews = #[ref] ∧ plan.inputs[k]? = some resident ∧
    (reference.ok = true ∧ reference.err = true ∧ hasLoan reference = false) ∧
    (held.ok = true ∧ held.err = true ∧ Direct held reference) ∧
    vacantSlots plan.formals = #[(item,out)] ∧ item.ok = true ∧ item.err = false ∧
    ReadableWord item reference ∧ plan.copiedWord = some out ∧ plan.ok.outputs = #[out]

private theorem bound_some {p : Prop} [Decidable p] {k : Except String (Option α)}
    (hit : (if p then pure none else k) = .ok (some r)) : k = .ok (some r) := by
  split at hit
  · cases hit
  · exact hit

private theorem stable {fs : Array Formal} (all : fs.all (fun f => !f.entry || (f.ok && f.err)) = true)
    (live : ProviderInputs.Live fs i f) : f.ok = true ∧ f.err = true := by
  simpa [live.2] using Array.all_eq_true_iff_forall_mem.mp all f (Array.mem_of_getElem? live.1)

private def arguments (k : Nat) (reference held : Formal) :=
  (if 1 - k == 0 then #[reference,held] else #[held,reference]).map fun f => (f.name,f.ty)

private theorem positions {k : Nat} (lt : k < 2) (reference held : Formal) :
    (arguments k reference held)[1-k]? = some (reference.name,reference.ty) ∧
    (arguments k reference held)[k]? = some (held.name,held.ty) := by
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> simp [arguments]

/-- Both inputs remain live. The slot marked for copying is a plain word
    or a direct loan from the parent, independently of parameter order. -/
theorem operation (unique : ProviderInputs.Unique plan.formals)
    (hit : operation? c env owners d fn sig = .ok (some plan)) :
    (∃ proc, c.target d fn.body = .ok (plan.callee,proc) ∧ plan.formals = proc.formals.toArray) ∧
    Operation env owners sig plan := by
  unfold operation? at hit
  dsimp only at hit
  simp only [pure_bind,refused_bind] at hit
  have hit := bound_some hit
  obtain ⟨_,hit⟩ := pass hit
  obtain ⟨⟨k,role⟩,chosen,hit⟩ := except_bind_ok_iff.mp hit
  dsimp only at hit
  obtain ⟨size,hit⟩ := pass hit
  obtain ⟨parent,hit⟩ := pass hit
  obtain ⟨view,hit⟩ := pass hit
  obtain ⟨edit,hit⟩ := pass hit
  obtain ⟨carrier,physical,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨⟨callee,proc⟩,target,hit⟩ := except_bind_ok_iff.mp hit
  dsimp only at hit
  obtain ⟨_,hit⟩ := pass hit
  obtain ⟨⟨reference,ref⟩,incoming,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨held,resident,hit⟩ := except_bind_ok_iff.mp hit
  dsimp only at hit
  obtain ⟨stays,hit⟩ := pass hit
  by_cases free : hasLoan reference = true
  · rw [if_pos free] at hit; cases hit
  rw [if_neg free] at hit
  obtain ⟨lent,hit⟩ := pass hit
  obtain ⟨⟨item,out⟩,vacant,hit⟩ := except_bind_ok_iff.mp hit
  dsimp only at hit
  obtain ⟨successOnly,hit⟩ := pass hit
  have selected : SelectedRole env sig k role := by
    obtain ⟨⟨⟨name,ty⟩,i⟩,at_,ok⟩ := Array.mem_filterMap.mp (require_mem chosen)
    dsimp only at ok
    split at ok
    · next n =>
      obtain ⟨r,found,ok⟩ := Option.bind_eq_some.mp ok
      obtain ⟨_,flag,ret⟩ := Option.bind_eq_some.mp ok
      cases ret
      refine ⟨name,n,Array.mk_mem_zipIdx_iff_getElem?.mp at_,found,?_⟩
      cases kind : role.kind
      · rw [kind] at flag
        cases flag
      · rfl
    · cases ok
  have two : sig.params.size = 2 := eq_of_beq size
  have lt : k < 2 := by
    obtain ⟨_,_,at_,_⟩ := selected
    exact two ▸ (Array.getElem?_eq_some_iff.mp at_).1
  have other : 1-k < sig.params.size := by omega
  have source : (sig.params[1-k]?).map Prod.snd = some role.parent := by
    simpa [getElem!_pos sig.params (1-k) other,other] using eq_of_beq parent
  have input := ((ProviderInputs.selected _).mp (require_mem incoming)).1
  obtain ⟨mem,fits⟩ := Array.mem_filter.mp (require_mem resident)
  obtain ⟨at_,pos⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨entry,ty⟩ := Bool.and_eq_true_iff.mp fits
  have owner : ProviderInputs.Live proc.formals.toArray at_ held := ⟨pos,entry⟩
  have loan : Direct held reference := by simpa [Direct,lentBy,and_assoc] using lent
  by_cases word : item.ty = .word
  case' pos =>
    rw [word] at hit
    dsimp only at hit
    by_cases bad : hasLoan item = true
    case pos => rw [if_pos bad] at hit; cases hit
    case' neg =>
      rw [if_neg bad] at hit
      have output : ReadableWord item reference := .inl ⟨word,Bool.eq_false_iff.mpr bad⟩
  case' neg =>
    have returned : item.ty = .ref .word := by
      split at hit
      · next eq => exact (word eq).elim
      · assumption
      · cases hit
    rw [returned] at hit
    obtain ⟨dep,hit⟩ := pass hit
    have output : ReadableWord item reference := .inr ⟨returned,by simpa [Direct,lentBy,and_assoc] using dep⟩
  all_goals
    split at hit
    · obtain ⟨_,hit⟩ := pass hit
      obtain ⟨err,_,hit⟩ := except_bind_ok_iff.mp hit
      obtain ⟨inputs,bound,hit⟩ := except_bind_ok_iff.mp hit
      cases hit
      have matches_ := (ProviderInputs.bind_iff unique).mp bound
      have order := positions lt reference held
      have parentKept := stable stays input
      have heldKept := stable stays owner
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at successOnly
      exact ⟨⟨proc,target,rfl⟩,k,role,carrier,reference,held,item,ref,at_,out,
        two,selected,source,as_mode _ _ view,as_mode _ _ edit,physical,
        requireSlot_iff.mp incoming,owner,eq_of_beq ty,
        matches_.slot unique input order.1,rfl,matches_.slot unique owner order.2,
        ⟨parentKept.1,parentKept.2,Bool.eq_false_iff.mpr free⟩,⟨heldKept.1,heldKept.2,loan⟩,
        requireSlot_iff.mp vacant,successOnly.1,successOnly.2,output,rfl,rfl⟩
    · cases hit

end ViveProofs.Surface.ProviderResidents
