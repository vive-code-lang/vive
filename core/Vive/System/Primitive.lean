import Vive.System.Variants
import Vive.SystemView

namespace Vive.System

theorem typed_arg {x : State} {t : Ctx} {d} (rep : Rep d t x) {a : Arg}
    (ha : a.typed t = true) : ∃ v, a.eval x = some v := by
  cases a with
  | lit v => exact ⟨v, rfl⟩
  | reg i => exact rep.wordAt (by simpa [Vive.Core.IR.Arg.typed] using ha)

private theorem writableRow (rep : Rep d t x) {i : Nat} (h : writable t i = true) :
    ∃ row, x[i]? = some row ∧ row.val.kind ≠ .owner := by
  cases ht : t[i]? with
  | none => simp [writable, ht] at h
  | some k =>
    obtain ⟨r, hr, hk⟩ := rep.slotAt ht
    exact ⟨r, hr, by simpa [writable, ht, hk] using h⟩

private theorem presentRow (rep : Rep d t x) {i : Nat} (h : present t i = true) :
    ∃ row, x[i]? = some row := by
  cases ht : t[i]? with
  | none => simp [present, ht] at h
  | some k =>
    obtain ⟨row, hr, _⟩ := rep.slotAt ht
    exact ⟨row, hr⟩

private theorem setExisting {xs : List α} (found : xs[i]? = some a) : xs.set i a = xs := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
  exact List.set_getElem_self hi

private theorem setSame (h : Rep d t x) {i old fresh} (hit : x[i]? = some old)
    (bank : fresh.bank = old.bank) (same : fresh.val.kind = old.val.kind) (acct : Accounted fresh) :
    Rep d t (x.set i fresh) := by
  have oldKind : t[i]? = some fresh.val.kind := by rw [← h.typed]; simp [shape, same, hit]
  simpa [setExisting oldKind] using h.setRow hit bank acct

private theorem vacant_val {v : Val} (h : v.kind = .vacant) : v = .vacant := by
  cases v <;> simp_all [Val.kind]

private theorem owner_val {v : Val} (h : v.kind = .owner) : ∃ epoch cells, v = .owner epoch cells := by
  cases v <;> simp_all [Val.kind]

private theorem move_ok (h : Rep d t x) {src dst : Nat} {k : Kind} (fromK : t[src]? = some k)
    (toK : t[dst]? = some .vacant) :
    ∃ a b, x[src]? = some a ∧ x[dst]? = some b ∧
    Rep d ((t.set src .vacant).set dst k) ((x.set src {b with val := .vacant}).set dst a) := by
  obtain ⟨a, hs, ha⟩ := h.slotAt fromK
  obtain ⟨b, hd, hb⟩ := h.slotAt toK
  have bv := vacant_val hb
  have vacant : {b with val := Val.vacant} = b := by cases b; simp_all
  refine ⟨a, b, hs, hd, ?_⟩
  rw [vacant]
  obtain ⟨si, aval⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨di, bval⟩ := List.getElem?_eq_some_iff.mp hd
  have swapped : ((x.set src b).set dst a).Perm x := by simpa [aval, bval] using List.set_set_perm si di
  exact ⟨by simpa [shape, List.map_set, hb, ha] using congrArg (fun t => (t.set src .vacant).set dst k) h.typed,
    (swapped.map Row.bank).trans h.bankPerm, h.unique,
    fun row hr => h.accounted row (swapped.mem_iff.mp hr)⟩

theorem cleanup_rep (rep : Rep d t x) : Rep d (t.map fun _ => .vacant) (x.map Row.kill) := by
  constructor
  · simp [shape, ←rep.typed, Function.comp_def, Row.kill, Val.kind]
  · simpa [banks, Function.comp_def] using rep.bankPerm
  · exact rep.unique
  · intro r mem; obtain ⟨old, inX, rfl⟩ := List.mem_map.mp mem
    exact kill_accounted (rep.accounted _ inX)

/-- An executable type transfer justifies a step of the independent raw machine.
Bounds failures and allocation refusal reach a defined error edge with custody intact. -/
theorem primitive_sound {t : Ctx} {d : List Nat} {x : State} (rep : Rep d t x)
    (op : Op) (env : Bool) {outs : Option Ctx × Option Ctx} (admitted : checkOp op t = some outs) :
    ∃ b y u, exec op x env = some (b,y) ∧ Language.pick outs b = some u ∧ Rep d u y := by
  cases op with
  | variant v => exact VariantOp.sound rep admitted
  | set dst a =>
    simp [checkOp] at admitted
    obtain ⟨⟨wd, aa⟩, rfl⟩ := admitted
    obtain ⟨v, hv⟩ := typed_arg rep aa
    obtain ⟨r, hr, _⟩ := writableRow rep wd
    exact ⟨true, _, _, by simp [exec, hr, hv], rfl, rep.setWord wd v⟩
  | ctz dst a =>
    simp [checkOp] at admitted
    obtain ⟨⟨wd, aa⟩, rfl⟩ := admitted
    obtain ⟨v, hv⟩ := typed_arg rep aa
    obtain ⟨r, hr, _⟩ := writableRow rep wd
    exact ⟨true, _, _, by simp [exec, hr, hv], rfl, rep.setWord wd (trailingZeros v)⟩
  | bin f dst a b =>
    simp [checkOp] at admitted
    obtain ⟨⟨⟨wd, aa⟩, bb⟩, rfl⟩ := admitted
    obtain ⟨v, hv⟩ := typed_arg rep aa
    obtain ⟨w, hw⟩ := typed_arg rep bb
    obtain ⟨r, hr, _⟩ := writableRow rep wd
    exact ⟨true, _, _, by simp [exec, hr, hv, hw], rfl, rep.setWord wd (f.eval v w)⟩
  | test c a b =>
    simp [checkOp] at admitted
    obtain ⟨⟨aa, bb⟩, rfl⟩ := admitted
    obtain ⟨v, hv⟩ := typed_arg rep aa
    obtain ⟨w, hw⟩ := typed_arg rep bb
    exact ⟨c.eval v w, x, t, by simp [exec, hv, hw], by cases c.eval v w <;> rfl, rep⟩
  | allocate dst n =>
    simp [checkOp] at admitted
    obtain ⟨⟨wd, nn⟩, rfl⟩ := admitted
    obtain ⟨r, hr, hk⟩ := rep.slotAt wd
    obtain ⟨v, hv⟩ := typed_arg rep nn
    cases env with
    | false => exact ⟨false, _, _, by simp [exec, hr, hv], rfl, rep⟩
    | true =>
      let out := {r with next := r.next+1, val := Val.owner r.next (Array.replicate v.toNat 0)}
      have allocated : r.alloc? v.toNat = some out := rfl
      exact ⟨true, _, _, by simp [exec, hr, hv, allocated], rfl,
        rep.setRow (fresh := out) hr rfl (alloc_accounted (rep.rowAccounted hr) (vacant_val hk) allocated)⟩
  | grow slot n =>
    simp [checkOp] at admitted
    obtain ⟨⟨owned, nn⟩, rfl⟩ := admitted
    obtain ⟨r, hr, hk⟩ := rep.slotAt owned
    obtain ⟨v, hv⟩ := typed_arg rep nn
    obtain ⟨e, cells, tag⟩ := owner_val hk
    cases env with
    | false => exact ⟨false, x, t, by simp [exec, hr, hv, hk], rfl, rep⟩
    | true =>
      let out := {r with val := Val.owner e (cells ++ Array.replicate (v.toNat - cells.size) 0)}
      exact ⟨true, x.set slot out, t, by simp [exec, hr, hv, hk, Row.grow?, tag, out, Val.kind], rfl,
        setSame rep (fresh := out) hr rfl (by simp [out, tag, Val.kind])
          (replaceCells_accounted (rep.rowAccounted hr) tag _)⟩
  | load dst slot idx =>
    simp [checkOp] at admitted
    obtain ⟨⟨⟨wd, owned⟩, ii⟩, rfl⟩ := admitted
    obtain ⟨r, hr, hk⟩ := rep.slotAt owned
    obtain ⟨v, hv⟩ := typed_arg rep ii
    cases load : r.read? v.toNat with
    | none => exact ⟨false, _, _, by simp [exec, hv, hr, hk, load], rfl, rep⟩
    | some w => exact ⟨true, _, _, by simp [exec, hv, hr, hk, load], rfl, rep.setWord wd w⟩
  | store slot idx a =>
    simp [checkOp] at admitted
    obtain ⟨⟨⟨owned, ii⟩, aa⟩, rfl⟩ := admitted
    obtain ⟨r, hr, hk⟩ := rep.slotAt owned
    obtain ⟨v, hv⟩ := typed_arg rep ii
    obtain ⟨w, hw⟩ := typed_arg rep aa
    cases store : r.write? v.toNat w with
    | none => exact ⟨false, _, _, by simp [exec, hv, hw, hr, hk, store], rfl, rep⟩
    | some out =>
      have tag : out.val.kind = r.val.kind := by
        obtain ⟨epoch, cells, tag⟩ := owner_val hk
        simp [Row.write?, tag] at store
        obtain ⟨_, rfl⟩ := store; simp [tag, Val.kind]
      exact ⟨true, _, _, by simp [exec, hv, hw, hr, hk, store], rfl,
        setSame rep hr (write_bank store) tag (write_accounted (rep.rowAccounted hr) store)⟩
  | copy d off s start count =>
    simp [checkOp] at admitted
    obtain ⟨⟨⟨⟨⟨dd, ss⟩, od⟩, os⟩, cn⟩, rfl⟩ := admitted
    obtain ⟨dst, hd, kd⟩ := rep.slotAt dd
    obtain ⟨src, hs, ks⟩ := rep.slotAt ss
    obtain ⟨i, hi⟩ := typed_arg rep od
    obtain ⟨j, hj⟩ := typed_arg rep os
    obtain ⟨n, hn⟩ := typed_arg rep cn
    cases hc : dst.copy? src i.toNat j.toNat n.toNat with
    | none => exact ⟨false, _, _, by simp [exec, hd, hs, hi, hj, hn, kd, ks, hc], rfl, rep⟩
    | some out =>
      obtain ⟨e, _, cells, hv, ho⟩ := copy_owner hc
      refine ⟨true, x.set d out, t, by simp [exec, hd, hs, hi, hj, hn, kd, ks, hc], rfl, ?_⟩
      exact setSame rep (fresh := out) hd (by simp [ho]) (by simp [ho, hv, Val.kind])
        (ho ▸ replaceCells_accounted (rep.rowAccounted hd) hv cells)
  | move src dst =>
    cases fromK : t[src]? with
    | none => simp [checkOp, fromK] at admitted
    | some k =>
      simp [checkOp, fromK] at admitted
      obtain ⟨⟨_, toK⟩, rfl⟩ := admitted
      obtain ⟨a, b, hs, hd, moved⟩ := move_ok rep fromK toK
      exact ⟨true, _, _, by simp [exec, hs, hd], rfl, moved⟩
  | release slot =>
    simp [checkOp] at admitted
    obtain ⟨owned, rfl⟩ := admitted
    obtain ⟨r, hr, hk⟩ := rep.slotAt owned
    obtain ⟨epoch, cells, val⟩ := owner_val hk
    let out := {r.kill with saved := r.saved}
    have closed : r.close? = some out := by simp [Row.close?, val, out]
    exact ⟨true, _, _, by simp [exec, hr, closed], rfl,
      rep.setRow hr (close_bank closed) (close_accounted (rep.rowAccounted hr) closed)⟩
  | clear slot =>
    simp [checkOp] at admitted
    obtain ⟨wd, rfl⟩ := admitted
    obtain ⟨r, hr, noOwner⟩ := writableRow rep wd
    let out := {r with val := Val.vacant}
    have safe : Accounted out := by
      have ac := rep.rowAccounted hr
      cases value : r.val <;> simp_all [Accounted, out, value, Val.kind, Val.liveEpochs]
    exact ⟨true, _, _, by simp [exec, hr, out], rfl, rep.setRow (fresh := out) hr rfl safe⟩
  | cleanup =>
    simp [checkOp] at admitted; subst outs
    exact ⟨true, _, _, rfl, rfl, cleanup_rep rep⟩
  | save slot a =>
    simp [checkOp] at admitted
    obtain ⟨⟨existsSlot, aa⟩, rfl⟩ := admitted
    obtain ⟨r, hr⟩ := presentRow rep existsSlot
    obtain ⟨v, hv⟩ := typed_arg rep aa
    exact ⟨true, _, _, by simp [exec, hr, hv], rfl,
      setSame rep hr (save_bank r v) rfl (save_accounted (rep.rowAccounted hr) v)⟩
  | restore dst slot =>
    simp [checkOp] at admitted
    obtain ⟨⟨wd, existsSlot⟩, rfl⟩ := admitted
    obtain ⟨r, hr⟩ := presentRow rep existsSlot
    cases popped : r.restore? with
    | none => exact ⟨false, _, _, by simp [exec, hr, popped], rfl, rep⟩
    | some pair =>
      obtain ⟨v, out⟩ := pair
      exact ⟨true, _, _, by simp [exec, hr, popped], rfl,
        (setSame rep hr (restore_bank popped) (congrArg Val.kind (restore_val popped))
          (restore_accounted (rep.rowAccounted hr) popped)).setWord wd v⟩
  | views slot body =>
    simp [checkOp] at admitted
    obtain ⟨⟨owned, _⟩, rfl⟩ := admitted
    obtain ⟨r, hr, hk⟩ := rep.slotAt owned
    cases views : runView? body r env with
    | none => exact ⟨false, _, _, by simp [exec, hr, hk, views], rfl, rep⟩
    | some out =>
      obtain ⟨old, epoch, cells, haveOld, haveNew, _⟩ := runView_owner views
      exact ⟨true, _, _, by simp [exec, hr, hk, views], rfl,
        setSame rep hr (runView_bank views) (by simp [haveOld, haveNew, Val.kind])
          (runView_accounted (rep.rowAccounted hr) views)⟩

end Vive.System
