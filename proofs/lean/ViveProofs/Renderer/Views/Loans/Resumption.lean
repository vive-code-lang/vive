-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Loans.Anchors

/-! A private call can publish only addressed objects. Its local addresses stay in the callee frame, and the suspended homes of its callers retain their values. -/
namespace ViveProofs.Renderer.Views.Loans
open Vive.Core

open Vive C.Views
open C.Views.Loans
open C.Views.Call (Route Operand Site)
variable {w child : Worker} {s t : Slots} {site : Site} {rs : List Route}

private theorem generated {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases h; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,got,tail⟩ := Option.bind_eq_some.mp h
    obtain ⟨vs,rest,eq⟩ := Option.bind_eq_some.mp tail
    cases eq
    rcases List.mem_cons.mp mem with head | later
    · exact ⟨a,.head _,head ▸ got⟩
    · obtain ⟨x,m,r⟩ := ih rest later
      exact ⟨x,.tail _ m,r⟩

private theorem indirect {arg : Operand} {r : Route} (placed : arg.route vars formal = some r)
    (put : r.writes) : addressed vars r.slot arg := by
  cases arg <;> unfold Operand.route at placed
  all_goals
    obtain ⟨_,check,rest⟩ := Option.bind_eq_some.mp placed
    obtain ⟨i,at_,eq⟩ := Option.bind_eq_some.mp rest
    cases eq
    try contradiction
  rename_i arg _
  have pointer : arg.pointer = formal.mode.pointer := by
    unfold guard at check
    split at check <;> first | simpa using ‹(arg.pointer == formal.mode.pointer) = true› | contradiction
  have target : index? vars arg.place = some i := (Option.filter_eq_some.mp at_).1
  change formal.mode.pointer = true at put
  simp [addressed,pointer,put,target]

private theorem written (placed : site.routes vars params = some rs) (r : Route) (mem : r ∈ rs)
    (put : r.writes) : touched vars (.call site) r.slot := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp placed
  obtain ⟨bs,read,tail⟩ := Option.bind_eq_some.mp more
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp tail
  cases eq
  obtain ⟨⟨arg,p⟩,member,valid⟩ := generated read mem
  exact List.any_eq_true.mpr ⟨arg,(List.of_mem_zip member).1,indirect valid put⟩

private theorem unmodified (placed : site.routes w.vars params = some rs) (keep : ¬touched w.vars (.call site) i) :
    (Call.restore s t rs)[i]? = s[i]? := by
  have missing : (rs.zipIdx.find? fun (r,_) => r.slot == i && r.writes) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨r,j⟩ mem true_
    obtain ⟨slot,yes⟩ := Bool.and_eq_true_iff.mp true_
    exact keep (beq_iff_eq.mp slot ▸ written placed r (List.fst_mem_of_mem_zipIdx mem) yes)
  by_cases hi : i < s.size
  · simp [Call.restore,hi,missing]
  · simp [Call.restore,Array.getElem?_eq_none (Nat.le_of_not_gt hi),hi]

private theorem noLocal (pins : Pinned w l t) (i : Nat) (formal : i < w.params.length) :
    t[i]! ≠ some (.loan (some home) x) := by
  intro present
  have got : t[i]? = some (some (.loan (some home) x)) := by
    rw [getElem!_def] at present
    cases seen : t[i]? <;> simp [seen] at present
    rw [present]
  have := (pins.bound got).local_
  omega

theorem restore_of (pins : Pinned w l s) (remote : ∀ i k v, i < rs.length → t[i]! ≠ some (.loan (some k) v))
    (placed : site.routes w.vars params = some rs) (fetch : w.fetch l = some (.call site))
    (next : dst ∈ (Block.call site).targets) : Pinned w dst (Call.restore s t rs) := by
  constructor
  intro i k x got
  have hi : i < s.size := by simpa [Call.restore] using (Array.getElem?_eq_some_iff.mp got).1
  have old : s[i]? = some (some (.loan (some k) x)) := by
    simp [Call.restore,hi] at got
    split at got
    · rename_i r j found
      have formal := List.snd_lt_of_mem_zipIdx (List.mem_of_find?_eq_some found)
      exact (remote j k x formal got).elim
    · simpa [hi]
  exact carry fetch next (pins.bound old) (fun h => unmodified placed h)

theorem restore (pins : Pinned w l s) (remote : Pinned child ret t) (arity : rs.length = child.params.length)
    (placed : site.routes w.vars params = some rs) (fetch : w.fetch l = some (.call site))
    (next : dst ∈ (Block.call site).targets) : Pinned w dst (Call.restore s t rs) :=
  restore_of pins (fun j _ _ h => noLocal remote j (arity ▸ h)) placed fetch next

theorem exclusive {i k : Nat} (pins : Pinned w l s) (fetch : w.fetch l = some (.call site))
    (placed : site.routes w.vars params = some rs) (seen : s[i]? = some (some (.loan (some k) x))) :
    readWord s k = some x ∧ (∀ r ∈ rs, r.writes → r.slot ≠ k) ∧
      ∀ result, readWord (Call.restore s result rs) k = some x := by
  have hold := pins.bound seen
  obtain ⟨set,where_,valid⟩ := hold.held
  have untouched := (valid l where_ _ fetch).1
  refine ⟨hold.live,?_,fun _ => ?_⟩
  · exact fun r mem put same => untouched (same ▸ written placed r mem put)
  · simpa [readWord,unmodified placed untouched] using hold.live

end ViveProofs.Renderer.Views.Loans
