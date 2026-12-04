-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Programs

/-! An interprocedural termination proof may need the actual value of
    a completed local request. Its contract relates the returned
    packet to the original word operands under every grant and channel.
    A window also consumes operands used to form its descriptor. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Contracts
open Borrowed (Definition Program Channel Admission)

abbrev Spec := Packet → Packet → Prop
abbrev Law := Event → Prop

abbrev TestPacket := Packet → Prop
def returns (post : TestPacket) : Option Packet → Prop
  | none => True
  | some ws => post ws

def Result (post : Spec) (args : Packet) := returns (post args)

def Valid (p : Borrowed.Program) (key : String) (spec : Spec) :=
  ∀ {d xs ws roots}, p key = some d → d.decl.params.read xs = some (ws,roots) →
    ∀ (policy : Admission) (ch : Channel),
      let src := (p.scheduled policy).on ch
      Ends (dispatch src) (Result spec ws) (start src key xs)

theorem Valid.settled (ok : Valid p key spec) : Settled p key := by
  intro grant ch xs
  let src := (p.scheduled grant).on ch
  cases lookup : src key
  · exact Settled.absent lookup grant ch xs
  · rename_i d
    cases args : d.decl.params.read xs
    · change Ends (dispatch src) _ (start src key xs)
      simp only [start,lookup,args]; exact Ends.blocked
    · rename_i pair
      exact (ok (d := d) (ws := pair.1) (roots := pair.2) lookup args grant ch).weaken (fun _ _ => True.intro)

def Plain (ls : List Loan) := ∀ l ∈ ls, l.window = false
instance : Decidable (Plain ls) := by unfold Plain; infer_instance

private theorem supplied {fs : Borrowed.Formals} {ls : List Loan} (plain : Plain ls)
    (sent : fs.supply env ls args = some xs) : ∃ roots, fs.read xs = some (args,roots) := by
  induction fs generalizing args ls xs with
  | nil => cases ls <;> cases args <;> cases sent; exact ⟨_,rfl⟩
  | cons f fs ih =>
    cases f with
    | word =>
      cases args
      · cases ls <;> cases sent
      · obtain ⟨_,hit,rfl⟩ := Option.map_eq_some'.mp sent
        obtain ⟨roots,read⟩ := ih plain hit
        exact ⟨roots,by simp [Borrowed.Formals.read,read]⟩
    | view n ty =>
      cases ls with
      | nil => cases args <;> cases sent
      | cons loan ls =>
        have scope := plain loan (.head _)
        cases k : env loan.name <;> simp [Borrowed.Formals.supply,Loan.take,k,scope] at sent
        rename_i view
        cases sub : Borrowed.Formals.supply env fs ls args <;> simp [sub] at sent
        obtain ⟨typed,rfl⟩ := sent
        obtain ⟨roots,read⟩ := ih (fun q h => plain q (.tail _ h)) sub
        simp [Borrowed.Formals.read,typed,read]

def declares (specs : String → Spec) (e : Event) :=
  match e.request with
  | .procedure n ls => Plain ls → Result (specs n) e.args e.answer
  | _ => True

def Children (p : Borrowed.Program) (d : Definition) (specs : String → Spec) (n : String) :=
  ∀ k, d.resolve n = some k → Valid p k (specs n)

def Enters (send : Dispatch ι ω) (site : ι) (ok : String → Prop) (rules : Law) :=
  ∀ {req}, Covered ok (names req) → ∀ {args s c z}, send site req args s c z → Ends send (fun x => rules ⟨req,args,x⟩) c

theorem enters (p : Borrowed.Program) (d : Definition) (admit : Admission) (c : Channel) (roots : Roots) (specs : String → Spec) :
    Enters (dispatch ((p.scheduled admit).on c)) ⟨d,roots⟩ (Children p d specs) (declares specs) := by
  intro req covered args s b z sent
  cases req
  case procedure name ls =>
    obtain ⟨k,proc,xs,found,chosen,_,read,rfl,_⟩ := sent
    have proof : Valid p k (specs name) := covered name (by simp [names]) k found
    by_cases valid : Plain ls
    · obtain ⟨env,parsed⟩ := supplied valid read
      exact (proof chosen parsed admit c).weaken (fun _ h _ => h)
    · exact (proof.settled admit c xs).weaken (fun _ _ h => (valid h).elim)
  all_goals obtain ⟨_,_,rfl⟩ := sent; exact .done True.intro

abbrev Checked (rule : Law) (log : List Event) := ∀ e ∈ log, rule e

private theorem issue {rule : Option Packet → Prop} (child : ∀ {c w z}, send i req args w c z → Ends send rule c)
    (rest : ∀ v, rule v → Ends send Q (r v)) : Ends send Q (.request i req args r) := by
  refine .mk (fun eq => by cases eq) ?_
  intro _ _ _ go
  cases go with
  | request entered => exact (child entered).seq rest

theorem compute (h : Knows ok a) (calls : Enters send env ok rules) :
    Ends send (fun x => ∃ log, a.Run log x ∧ Checked rules log) (Code.compute env a) := by
  induction a with
  | done => exact .done ⟨[],.done,by simp [Checked]⟩
  | early => exact .blocked
  | ask n xs k ih =>
    refine issue (fun step => calls h.1 step) (fun v ok => ?_)
    exact (ih v (h.2 v)).weaken fun _ ⟨_,ran,verified⟩ => ⟨_,.ask ran,List.forall_mem_cons.mpr ⟨ok,verified⟩⟩

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
