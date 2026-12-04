-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Actuals

/-! An incoming reader keeps its descriptor and logical parents.
    A new reader uses the final write to its actual slot. Its
    callee-supplied path composes with the caller's ancestry. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
variable {g : Env} {f : Frame} {d : Proc} {i : Nat} {dst : Slot}

theorem read_bound (read : readType (g.ty i)) : i < g.slots.size := by
  by_cases inside : i < g.slots.size
  · exact inside
  rw [Env.ty,Env.slot,getElem?_neg g.slots i inside] at read
  contradiction

theorem output_named (sig : Signature (g.withProc d)) (slot : dst ∈ d.args)
    (kind : readType dst.ty) (empty : dst.live ≠ true) : dst.origins.isSome := by
  cases origin : dst.origins
  · have live := ((sig.formal slot).2.2.1 ⟨loan_borrowed (read_loan kind),by simp [origin]⟩).1
    exact (empty live).elim
  rfl

private theorem from_actual {xs : List Nat} {k : Nat} (read : Reads g f (.call name [] xs ws)) (callee : g.callee name = some d)
    (actual : xs[k]? = some i) (formal : d.args[k]? = some dst)
    (ty : readType dst.ty) (roots : formalRoots d xs dst = some src) : From g f i src := by
  have pair : (i,dst) ∈ xs.zip d.args := by
    apply List.mem_of_getElem? (i:=k)
    simp [List.zip,List.getElem?_zipWith,actual,formal]
  have loan := loan_borrowed (read_loan ty)
  have made := ((read.arguments callee) _ pair).2.2.2 _ (Option.mem_toList.mpr roots)
  simpa only [loan,if_true] using made

theorem Links.resume [Resources] (links : Links g f s) (frame : Realizes g f s)
    (sig : Signature (g.withProc d)) (app : Application g d [] xs ws)
    (callee : g.callee name = some d) (read : Reads g f (.call name [] xs ws))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (kept : Same d args slots)
    (returned : ReturnsFrom d args ok slots)
    (names : KeptNames g s (restoreArgs (moveArgs s xs) xs (restoreParents views slots))) :
    Links g (result g f (.call name [] xs ws) ok) (restoreArgs (moveArgs s xs) xs (restoreParents views slots)) := by
  let next := result g f (.call name [] xs ws) ok
  let out := restoreArgs (moveArgs s xs) xs (restoreParents views slots)
  intro i kind ne
  change parents next i ≠ [] at ne
  have old (eqs : next[i]? = f[i]? ∧ out[i]? = s[i]?) : Link g next out i := by
    intro ty active v held base scope
    have ps : parents next i = parents f i := by simp only [parents,eqs.1]
    have value : s[i]! = some v := by simpa only [CallInventory.value_eq_join,eqs.2] using held
    rw [ps] at active scope
    apply links i ty active v value base
    exact scope.transfer (fun _ _ ty _ hit => restored_live app callee read frame prep kept ty hit)
  by_cases live : Holds f i true
  · have loan := read_loan kind
    exact old ⟨call_descriptor sig app callee read loan live,restored_descriptor app callee read loan live prep kept⟩ kind ne
  by_cases arg : i ∈ xs
  · have bound := frame.width.symm ▸ read_bound kind
    obtain ⟨k,dst,actual,formal,writes,value⟩ := call_position (ts:=[]) (ws:=ws) (ok:=ok)
      (values:=restoreParents views slots) callee app.2.1 arg bound frame.size
    change ∀ v, capture g d xs i dst ok = some v → next[i]? = some v at writes
    have ty := (actual_read app actual formal).symm.trans kind
    have input := actual_live callee read actual formal
    have member := List.mem_of_getElem? formal
    have named := output_named sig member ty (fun yes => live (yes ▸ input))
    obtain ⟨src,origin⟩ : ∃ src, formalRoots d xs dst = some src :=
      Option.isSome_iff_exists.mp (by simpa [formalRoots,origins] using named)
    cases active : d.liveOnExit ok dst
    · have empty := writes .vacant (by simp [capture,active])
      simp [parents,empty,SlotState.parents] at ne
    have state := writes _ (show capture g d xs i dst ok = some (issued g i src) by simp [capture,active,origin])
    have new_ : parents next i = ((g.roots i).getD src).roots := by
      unfold parents
      rw [state]
      exact issue_parents kind
    have derived : Derived g s out src.roots i := by
      intro base support v held
      have got : slots[k]! = some v := ((unwindowed app actual formal ty prep).2.symm.trans value.symm).trans held
      obtain ⟨root,old_,edge⟩ := returned formal ty named active _ got
      obtain ⟨parent,mem,read_,start⟩ := old_.actual app prep origin
      exact projected ((support parent mem).2 read_ root start) edge
    exact links.publish names (Retains.call sig app callee read prep kept member origin) derived
      (from_actual read callee actual formal ty origin) new_ kind ne
  exact old (call_skipped callee arg) kind ne

end Vive.Core.Reference.Typed.Loans
