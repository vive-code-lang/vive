-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Signatures
import ViveProofs.Surface.ProviderOutputs.Projection
import ViveProofs.Surface.ProviderInputs
import ViveProofs.Surface.ProviderVariants

/-! Relate logical takes to both physical exits of split and stored owner calls. -/
namespace ViveProofs.Surface.ProviderOutputs
open Vive.Surface
open Provider

private abbrev Mapped := ((String × Ty) × ParamMode) × Nat

private theorem take_iff (mode : ParamMode) : (mode == .take) = true ↔ mode = .take := by
  cases mode <;> constructor <;> intro h <;> first | contradiction | rfl

private theorem collect (rows : List Mapped) (before : Std.HashSet Nat) (env : TypeEnv) :
    i ∈ rows.foldl (fun taken (((_,t),mode),slot) =>
      if mode == .take && env.isResource t then taken.insert slot else taken) before ↔
    i ∈ before ∨ ∃ n t, (((n,t),.take),i) ∈ rows ∧ env.isResource t = true := by
  induction rows generalizing before with
  | nil => simp
  | cons row rs ih =>
    obtain ⟨⟨⟨n,t⟩,mode⟩,j⟩ := row
    rw [List.foldl_cons,ih]
    cases mode <;> cases resource : env.isResource t <;>
      simp [resource,take_iff,List.mem_cons,or_and_right,exists_or,and_assoc,or_assoc]
    rw [eq_comm (a := j),or_left_comm]

/-- A take names a position in the caller's parameters. Its physical slot
    is the resolved input at that position, which may have another name. -/
def Taken (env : TypeEnv) (sig : FunctionType) (inputs : Array Nat) (i : Nat) : Prop :=
  ∃ (k : Nat) (n : String) (t : Ty), sig.params[k]? = some (n,t) ∧ sig.modes[k]? = some ParamMode.take ∧
    inputs[k]? = some i ∧ env.isResource t = true

theorem transfers_iff : i ∈ transfers env (sig.params.zip sig.modes) inputs ↔ Taken env sig inputs i := by
  unfold transfers
  rw [←Array.foldl_toList,collect]
  simp only [Std.HashSet.not_mem_empty, false_or, Array.mem_toList]
  simp only [Taken,Array.mem_iff_getElem?,Array.getElem?_zip_eq_some]
  constructor
  · rintro ⟨n,t,⟨k,⟨param,mode⟩,slot⟩,resource⟩
    exact ⟨k,n,t,param,mode,slot,resource⟩
  · rintro ⟨k,n,t,param,mode,slot,resource⟩
    exact ⟨n,t,⟨k,⟨param,mode⟩,slot⟩,resource⟩

private theorem resolved (unique : ProviderInputs.Unique fs)
    (hit : ownerInputs callee fs env sig explicit carriers = .ok (plan,taken)) :
    plan.callee = callee ∧ plan.formals = fs ∧
      taken = transfers env (sig.params.zip sig.modes) plan.inputs ∧
      ∃ args, ProviderInputs.Mapping fs args plan.inputs := by
  unfold ownerInputs at hit
  by_cases full : fs.all (!hasLoan ·) = true
  · simp only [full,↓reduceIte,pure_bind] at hit
    obtain ⟨_,_,hit⟩ := except_bind_ok_iff.mp hit
    obtain ⟨inputs,read,hit⟩ := except_bind_ok_iff.mp hit
    split at hit
    · cases hit
      exact ⟨rfl,rfl,rfl,_,(ProviderInputs.bind_iff unique).mp read⟩
    · contradiction
  · simp only [full,↓reduceIte,refused_bind] at hit
    contradiction

/-- Both exits of a split call use the actual input mapping of the selected
    procedure. The original masks and physical carriers are unchanged. -/
theorem selected (unique : ProviderInputs.Unique proc.formals.toArray)
    (hit : bindOwned callee proc env owners sig explicit carriers = .ok plan) :
    plan.callee = callee ∧ plan.formals = proc.formals.toArray ∧
      (∃ args, ProviderInputs.Mapping plan.formals args plan.inputs) ∧
      ∃ ok err, exitsOf env sig.result = .ok (ok,err) ∧
        ∀ success, ownerEdge env owners sig plan (transfers env (sig.params.zip sig.modes) plan.inputs)
          success (if success then ok else err) = .ok (plan.edge success) := by
  unfold bindOwned at hit
  obtain ⟨⟨base,taken⟩,read,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨name,formals,takes,args,mapping⟩ := resolved unique read
  simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure_bind] at hit
  obtain ⟨⟨ok,err⟩,alts,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨okEdge,accept,hit⟩ := except_bind_ok_iff.mp hit
  obtain ⟨errEdge,refuse,hit⟩ := except_bind_ok_iff.mp hit
  cases hit
  refine ⟨name,formals,⟨args,by simpa [formals] using mapping⟩,ok,err,alts,?_⟩
  subst taken
  intro success
  cases success
  · exact refuse
  · exact accept

/-- Retained owners cannot become results. A take that stays live returns
    its original Core slot on that exit, including on refusal. -/
theorem returned_owner (unique : ProviderInputs.Unique proc.formals.toArray)
    (hit : bindOwned callee proc env owners sig explicit carriers = .ok plan)
    (decl : proc.formals.toArray[i]? = some f) (owner : f.ty ≠ .word) :
    (plan.edge success).outputs.toList.Nodup ∧
      (i ∈ (plan.edge success).outputs ↔
        (if success then f.ok else f.err) = true ∧ (f.entry = false ∨ Taken env sig plan.inputs i)) := by
  obtain ⟨_,same,_,_,_,_,both⟩ := selected unique hit
  have at_ : plan.formals[i]? = some f := by simpa [same] using decl
  obtain ⟨distinct,all⟩ := custody (both success)
  refine ⟨distinct,?_⟩
  let taken := transfers env (sig.params.zip sig.modes) plan.inputs
  have covered : i ∈ (plan.edge success).outputs.toList ↔
      i ∈ (offered plan.formals taken success).map Prod.snd := by
    rcases all with perm | ⟨status,_,word,_,_,eligible,tag,perm⟩
    · exact perm.mem_iff
    · have diff : i ≠ status := by
        rintro rfl
        have eq : f = word := Option.some.inj (at_.symm.trans eligible.1)
        exact owner (eq ▸ tag)
      simpa [diff] using perm.mem_iff (a := i)
  rw [←Array.mem_toList,covered,List.mem_map]
  constructor
  · rintro ⟨⟨actual,j⟩,mem,rfl⟩
    obtain ⟨read,live,take⟩ := offered_iff.mp mem
    cases Option.some.inj (at_.symm.trans read)
    exact ⟨live,take.imp_right transfers_iff.mp⟩
  · rintro ⟨live,take⟩
    exact ⟨(f,i),offered_iff.mpr ⟨at_,live,take.imp_right transfers_iff.mpr⟩,rfl⟩

private def consumed (taken : Std.HashSet Nat) (row : Formal × Nat) : Prop :=
  row.2 ∈ taken → row.1.ok = false ∧ row.1.err = false

private theorem checked (taken : Std.HashSet Nat) (fs : Array Formal)
    {step : Formal × Nat → Unit → Except String (ForInStep Unit)} (value : CallPlan)
    (each : ∀ row r, step row () = .ok r ↔ consumed taken row ∧ r = .yield ()) :
    (do forIn fs.zipIdx () step; pure value) = .ok out ↔
      (∀ (i : Nat) f, fs[i]? = some f → i ∈ taken → f.ok = false ∧ f.err = false) ∧ out = value := by
  rw [←Array.forIn_toList,except_forIn_result each]
  simp only [Array.mem_toList,Prod.forall,Array.mk_mem_zipIdx_iff_getElem?,consumed]
  exact and_congr_left fun _ => forall_comm

theorem stored_consumed_iff
    (read : ownerInputs callee proc.formals.toArray env sig explicit carriers = .ok (plan,taken)) :
    bindOwned callee proc env owners sig explicit carriers (some v) = .ok out ↔
      (∀ (i : Nat) f, plan.formals[i]? = some f → i ∈ taken → f.ok = false ∧ f.err = false) ∧
      out = {plan with stored := some v} := by
  unfold bindOwned
  rw [read]
  apply checked
  rintro ⟨f,i⟩ move
  dsimp only [consumed]
  cases m : taken.contains i <;> cases s : f.ok <;> cases e : f.err <;>
    simp [m,s,e,Std.HashSet.mem_iff_contains,bind,Except.bind,pure,Except.pure] <;> exact eq_comm

/-- A stored variant is the only output. No transferred slot can also
    survive independently on success or refusal. -/
theorem stored {arms : Alternatives} (distinct : (arms.toList.map Prod.fst).Nodup)
    (unique : ProviderInputs.Unique proc.formals.toArray)
    (hit : (do
      let v ← storedVariant c proc arms
      bindOwned callee proc env owners sig explicit carriers (some v)) = .ok plan) :
    plan.callee = callee ∧ plan.formals = proc.formals.toArray ∧
      (∃ args, ProviderInputs.Mapping plan.formals args plan.inputs) ∧
      (∃ v, plan.stored = some v ∧ ProviderVariants.Matches c proc arms v) ∧
      ∀ (i : Nat) f, proc.formals.toArray[i]? = some f → Taken env sig plan.inputs i →
        f.ok = false ∧ f.err = false := by
  obtain ⟨v,variant,admitted⟩ := except_bind_ok_iff.mp hit
  have read := admitted
  unfold bindOwned at read
  obtain ⟨⟨base,taken⟩,found,_⟩ := except_bind_ok_iff.mp read
  obtain ⟨name,formals,takes,args,mapping⟩ := resolved unique found
  obtain ⟨checked,rfl⟩ := (stored_consumed_iff found).mp admitted
  refine ⟨name,formals,⟨args,by simpa [formals] using mapping⟩,
    ⟨v,rfl,(ProviderVariants.stored_iff distinct).mp variant⟩,?_⟩
  intro i f pos moved
  rw [formals,takes] at checked
  exact checked i f pos (transfers_iff.mpr moved)

end ViveProofs.Surface.ProviderOutputs
