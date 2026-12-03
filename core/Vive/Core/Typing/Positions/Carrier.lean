-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Arguments
import Vive.Core.Typing.Positions.Reachable

/-! Every occupied scoped slot carries exactly its declared dependency.
    This follows from typed stores and signatures before checking whether
    the parent remains live, including at calls with type arguments. -/
namespace Vive.Core.Typing

variable {g : Env} {op : Op} {f : Frame} {i : Nat}

/-- Only the declaration at an actual call can supply an argument parent. -/
def CalleeSignature (g : Env) : Op → Prop
  | .call name .. => ∀ d ∈ (g.callee name).toList, Signature (g.withProc d)
  | _ => True

instance : Decidable (CalleeSignature g op) := by unfold CalleeSignature; split <;> infer_instance

theorem Headers.atOp (h : Headers g) (op : Op) : CalleeSignature g op := by
  unfold CalleeSignature
  split <;> try trivial
  exact fun _ member => h _ _ (Option.mem_toList.mp member)

def ActiveOrigins (g : Env) (f : Frame) :=
  ∀ i expected, (g.ty i).isLoan = false → g.roots i = some expected → Holds f i true → f[i]? = some (.loan expected)

theorem Positioned.active (known : Positioned g f) : ActiveOrigins g f :=
  fun i o ty name live => (known i o ty name live).1

theorem Assignment.active (sig : Signature g) (nom : Nominals g) (header : CalleeSignature g op) (shape : Shape g op)
    (edit : Assignment g f op ok i v) (kind : (g.ty i).isLoan = false) (origin : g.roots i = some src)
    (live : occupied v) : v = .loan src := by
  cases edit with
  | called member made =>
    obtain ⟨d,found,app⟩ := shape
    rw [found] at member made
    exact capture_position sig nom (header d (Option.mem_toList.mpr found)) app member kind origin made live
  | write _ => exact write_position kind origin
  | take _ => rw [takeState_empty] at live; contradiction
  | cleanup | clear => contradiction

theorem ActiveOrigins.entry (g : Env) : ActiveOrigins g (Typing.entry g) := by
  intro i src _ name active
  have bound := roots_bound name
  simp [at_entry bound,(entrant bound).mp active,name]

theorem ActiveOrigins.weaken (h : ActiveOrigins g a) (fit : Fits g a b) : ActiveOrigins g b := by
  intro i src own name active
  have same := fit.position (roots_bound name) own active
  rw [←same]
  exact h i src own name (by unfold Holds; rw [same]; exact active)

theorem ActiveOrigins.retire (h : ActiveOrigins g f) : ActiveOrigins g (Typing.retire g f op) := by
  intro i src own name active
  rw [retire_data own]
  unfold Holds at active
  rw [retire_data own] at active
  exact h i src own name active

theorem ActiveOrigins.advanceAt (h : ActiveOrigins g f) (sig : Signature g) (nom : Nominals g)
    (header : CalleeSignature g op) (shape : Shape g op) : ActiveOrigins g (Typing.result g f op ok) := by
  intro i src own name active
  rcases result_at g f op ok i with eq | ⟨v,issued,site⟩
  · rw [eq]
    exact h _ _ own name (by unfold Holds at active; rw [eq] at active; exact active)
  obtain ⟨_,there,live⟩ := active
  cases Option.some.inj (there.symm.trans issued)
  rw [issued,site.active sig nom header shape own name live]

theorem ActiveOrigins.result (h : ActiveOrigins g f) (sig : Signature g) (nom : Nominals g)
    (headers : Headers g) (shape : Shape g op) : ActiveOrigins g (Typing.result g f op ok) :=
  h.advanceAt sig nom (headers.atOp op) shape

theorem WellTyped.activeOrigins (typed : WellTyped p root notes) (path : Reached p root notes q pc) :
    ActiveOrigins (env p q.decl notes.plan) ((notes.point q.decl.name pc).getD default).frame := by
  refine typed.invariant (fun _ _ => ActiveOrigins.entry _) (fun _ _ _ _ known fit => known.weaken fit) ?_ path
  intro body_ at_ op y z prior fetch _ _ established ok
  obtain ⟨mem,_,_,_,_,_,ins,here,_,kind,_⟩ := reachable_typed typed prior
  cases Option.some.inj (here.symm.trans fetch)
  cases kind with
  | step ty _ => exact established.retire.result (typed.atProc _ mem).1.1 typed.fields typed.headers ty.1

end Vive.Core.Typing
