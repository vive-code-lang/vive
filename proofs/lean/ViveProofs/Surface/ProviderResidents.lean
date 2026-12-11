-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Residents
import ViveProofs.Surface.ProviderInputs

/-! Trace a resident producer through the selected Core declaration,
    its parent input and its single success-only result. -/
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
    item.ok = true ∧ item.err = false ∧ item.loanFrom = some reference.name ∧
    item.loanFromAny? = none ∧ item.pairedFrom? = none ∧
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

private theorem as_view (mode : Option ParamMode) (test : (mode == some .view) = true) :
    mode = some .view := by
  cases mode with
  | none => contradiction
  | some mode => cases mode <;> first | rfl | contradiction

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
    · contradiction
    · next extra =>
      obtain ⟨actuals,args,hit⟩ := except_bind_ok_iff.mp hit
      obtain ⟨err,refusal,hit⟩ := except_bind_ok_iff.mp hit
      obtain ⟨inputs,bound,hit⟩ := except_bind_ok_iff.mp hit
      have chosen : ((name,parent),slot) ∈ sig.params.zipIdx.filter (fun ((_,ty),_) => env.isResource ty) := by
        rw [requireSlot_iff.mp unambiguous]
        simp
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
            | contradiction
            | split at read
            | cases read; exact ⟨_,_,rfl,fun h => (same h).elim⟩
      have refAt : (reference,ref) ∈ liveSlots proc.formals.toArray (.ref carrier) := by
        rw [requireSlot_iff.mp incoming]
        simp
      have live := ((ProviderInputs.selected _).mp refAt).1
      have keeps := held live (anchored c carrier item.ty) carrier (by
        intro anchor_
        first | assumption | exact (anchor anchor_).elim) extra
      cases prior <;> dsimp only at hit
      case' some =>
        first
        | contradiction
        | obtain ⟨_,hit⟩ := pass hit
          obtain ⟨_,hit⟩ := pass hit
      all_goals
        cases hit
        have mapped := ((ProviderInputs.bind_iff unique).mp bound).slot unique live requested
        have mode := as_view _ (Bool.and_eq_true_iff.mp view).2
        simp [lentBy,and_assoc] at paired
        obtain ⟨ok,vacantErr,from_,any_,pair_,kind⟩ := paired
        refine ⟨⟨proc,target,rfl⟩,name,carrier,item,out,reference,ref,param,mode,physical,
          requireSlot_iff.mp incoming,requireSlot_iff.mp vacant,keeps,?_,ok,vacantErr,from_,any_,pair_,
          rfl,rfl,mapped,rfl,rfl⟩
        first
        | exact anchor_targets anchor
        | exact kind.resolve_left anchor

end ViveProofs.Surface.ProviderResidents
