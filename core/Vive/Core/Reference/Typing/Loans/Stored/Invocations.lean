-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Parameters

/-! A call maps a carrier and its single declared root together.
    The root's descriptor is shared at the callee's entry and
    retained during restoration of the caller. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (Attached)
variable {g : Env} {d : Proc} {xs : List Nat} {dst : Slot} {i j k : Nat} {s : Slots}

private theorem retain (old : Attached base v) (kept : ∀ x, base = some x → next = some x) : Attached next v := by
  induction old with
  | projected src path => exact .projected (kept _ src) path
  | records _ ih => exact .records ih
  | plain h => exact .plain h

private theorem passing (mark : tracks names ty) : ty.isBorrowed = false := by cases ty <;> first | contradiction | rfl

private theorem aligned (app : Application g d [] xs ws) (arg : xs[j]? = some i) (formal : d.args[j]? = some dst) :
    tracks names (g.ty i) = tracks names dst.ty := by
  have kind := (actual_type app arg formal).1
  simp only [List.zip_nil_right,Ty.subst_empty] at kind
  obtain eq | view := kind
  · rw [eq]
  have bare (t : Ty) (ok : t.isWindow) : tracks names t = false := by cases t <;> first | rfl | contradiction
  rw [bare _ (Ty.lends_windows view).1,bare _ (Ty.lends_windows view).2]

private theorem at_arg (app : Application g d ts xs ws) (formal : d.args[j]? = some dst) : ∃ i, xs[j]? = some i := by
  have bound : j < xs.length := app.2.1.symm ▸ (List.getElem?_eq_some_iff.mp formal).1
  exact ⟨xs[j],getElem?_pos xs j bound⟩

private theorem formal_parent (name : dst.origins = some (.exact n ())) (arg : xs[index d n]? = some i) :
    formalRoots d xs dst = some (.exact i none) := by
  unfold index at arg
  simp [formalRoots,origins,LoanOrigin.mapM,name,bind,pure,Id.run,arg]

private theorem formal_uses (mark : tracks names dst.ty) (rule : Formal g f d xs i dst)
    (src : formalRoots d xs dst = some origin) :
    g.roots i = some origin ∧ (dst.live → f[i]? = some (.loan origin)) := by
  have valid := rule.2.2.2 _ (Option.mem_toList.mpr src)
  simpa [passing mark] using valid

theorem Carriers.arguments [Resources] (h : Carriers names g f s) (frame : Realizes g f s)
    (app : Application g d [] xs ws) (callee : g.callee name = some d) (read : Reads g f (.call name [] xs ws))
    (prep : prepareCall s xs ws = .ok (some (args,views))) : Bound names d args args := by
  intro k dst formal mark n parent decl source kind v held
  obtain ⟨i,at_⟩ := at_arg app formal
  obtain ⟨j,root⟩ := at_arg app source
  have here := (aligned app at_ formal).trans mark
  have ty := (actual_read app root source).trans kind
  have start := (unwindowed (out:=s) app at_ formal (nonwindow mark) prep).1
  rw [start] at held
  have duty := actual_rule callee read at_ formal
  obtain ⟨origin,assigned⟩ := formal_uses mark duty (formal_parent decl root)
  have live : dst.live := (frame.presence duty.1).symm.trans (by simp [held])
  rw [(unwindowed (out:=s) app root source (read_window kind) prep).1]
  exact h i here j ty origin (assigned live) _ held

theorem Carriers.returned [Resources] (h : Carriers names (g.withProc d) f s)
    (sig : Signature (g.withProc d)) (ret : Returns (g.withProc d) f ok)
    (values : Parameters g.records d (d.liveOnExit ok) s) (same : Same d args s) : Bound names d args s := by
  intro i dst formal mark n parent decl root read v held
  have active : d.liveOnExit ok dst := (values i dst formal).present.symm.trans (by simp [held])
  have origin := declared_root sig formal decl
  have slot := result_state ret formal (nonwindow mark) active origin
  have carrier := h i (by simpa [Env.ty,argument_slot formal] using mark) (index d n)
    (by simpa [Env.ty,argument_slot root] using read) origin slot _ held
  obtain ⟨p,got,live,_⟩ := argument sig (List.mem_of_getElem? formal) decl
  cases Option.some.inj (got.symm.trans root)
  simpa only [CallInventory.value_eq_join,same _ ⟨_,root,live,read_loan read⟩] using carrier

private theorem parent_at (sig : Signature (g.withProc d)) (app : Application g d [] xs ws)
    (formal : d.args[k]? = some dst) (anchor : formalRoots d xs dst = some (.exact j none)) :
    ∃ name parent, dst.origins = some (.exact name ()) ∧ d.args[index d name]? = some parent ∧ xs[index d name]? = some j := by
  obtain ⟨n,decl,idx⟩ := source_name anchor
  obtain ⟨parent,at_,_,_⟩ := argument sig (List.mem_of_getElem? formal) decl
  obtain ⟨v,hit⟩ := at_arg app at_
  change j = (xs[index d n]?).getD xs.length at idx
  simp only [hit,Option.getD_some] at idx
  exact ⟨n,parent,decl,at_,idx.symm ▸ hit⟩

theorem Carriers.resume [Resources] (h : Carriers names g f s) (frame : Realizes g f s)
    (sig : Signature (g.withProc d)) (app : Application g d [] xs ws)
    (callee : g.callee name = some d) (read : Reads g f (.call name [] xs ws))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (kept : Same d args slots)
    (returned : Bound names d args slots) :
    Carriers names g (result g f (.call name [] xs ws) ok) (restoreArgs (moveArgs s xs) xs (restoreParents views slots)) := by
  intro i mark j ty origin slot value held
  refine retain (base := s[j]!) ?_ (fun _ old => restored_live app callee read frame prep kept ty old)
  by_cases mem : i ∈ xs
  · have bound := frame.width.symm ▸ roots_bound origin
    obtain ⟨k,dst,actual,formal,writes,physical_⟩ := call_position (ts:=[]) (ws:=ws) (ok:=ok)
      (values:=restoreParents views slots) callee app.2.1 mem bound frame.size
    have tracked := (aligned app actual formal).symm.trans mark
    have duty := actual_rule callee read actual formal
    have source : formalRoots d xs dst = some (.exact j none) := by
      cases live : d.liveOnExit ok dst
      · rw [writes .vacant (by simp [capture,live])] at slot
        cases slot
      cases chosen : formalRoots d xs dst
      · rw [writes .live (by simp [capture,live,chosen,passing tracked])] at slot
        cases slot
      exact (formal_uses tracked duty chosen).1.symm.trans origin
    obtain ⟨n,parent,named,at_,position⟩ := parent_at sig app formal source
    have kind := (actual_read app position at_).symm.trans ty
    rw [←(unwindowed (out:=s) app position at_ (read_window kind) prep).1]
    rw [physical_,(unwindowed app actual formal (nonwindow tracked) prep).2] at held
    exact returned formal tracked named at_ kind value held
  obtain ⟨state,val⟩ := call_skipped (ts:=[]) (f:=f) (s:=s) (ws:=ws) (ok:=ok)
    (values:=restoreParents views slots) callee mem
  apply h i mark j ty origin (state.symm.trans slot)
  simpa only [CallInventory.value_eq_join,val] using held

end Vive.Core.Reference.Typed.Loans.Stored
