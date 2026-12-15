import Vive.SystemOps
import Vive.SystemBank
import Vive.Language

namespace Vive.System

/-- Territories consist of bank names. Fresh allocations in either child use
epochs in its own banks. Splitting does not duplicate the issuer of any identity. -/
def Family (_ : Cut) (d left right : List Nat) : Prop := d.Perm (left ++ right) ∧ d.Nodup

def model : Language.Model (List Nat) Ctx State Cut Unit where
  rep d t x _ := Rep d t x
  world _ := True
  family := Family
  acts _ _ _ := True
  tolerates _ _ _ := True

theorem Rep.rowAccounted (h : Rep d t x) {i : Nat} (hx : x[i]? = some row) : Accounted row :=
  h.accounted row (List.mem_of_getElem? hx)

theorem Rep.slotAt (h : Rep d t x) {i : Nat} {k : Kind} (ht : t[i]? = some k) :
    ∃ r : Row, x[i]? = some r ∧ r.val.kind = k := by
  rw [← h.typed, shape, List.getElem?_map] at ht
  cases hx : x[i]? with
  | none => simp [hx] at ht
  | some r => exact ⟨r, rfl, by simpa [hx] using ht⟩

theorem Rep.wordAt (h : Rep d t x) (hw : t[i]? = some .word) :
    ∃ v, getWord? x i = some v := by
  obtain ⟨r, hx, hk⟩ := h.slotAt hw
  cases hv : r.val <;> simp [Val.kind, hv] at hk
  rename_i v
  exact ⟨v, by simp [getWord?, hx, hv]⟩

theorem Rep.setRow (h : Rep d t x) {i old fresh} (atSlot : x[i]? = some old)
    (bank : fresh.bank = old.bank) (acct : Accounted fresh) :
    Rep d (t.set i fresh.val.kind) (x.set i fresh) := by
  refine ⟨?_, ?_, h.unique, ?_⟩
  · calc
      shape (x.set i fresh) = (shape x).set i fresh.val.kind := List.map_set
      _ = _ := congrArg (·.set i fresh.val.kind) h.typed
  · have same : (banks x)[i]? = some old.bank := by simp [banks, atSlot]
    obtain ⟨bound, hold⟩ := List.getElem?_eq_some_iff.mp same
    change ((x.set i fresh).map Row.bank).Perm d
    rw [List.map_set, bank]
    change ((banks x).set i old.bank).Perm d
    rw [← hold, List.set_getElem_self bound]
    exact h.bankPerm
  · intro r hr
    exact (List.mem_or_eq_of_mem_set hr).elim (h.accounted _) (fun eq => eq ▸ acct)

theorem modify_eq_set_of_slot {x : State} (hx : x[i]? = some old) (f : Row → Row) :
    x.modify i f = x.set i (f old) := by
  letI : Inhabited Row := ⟨old⟩
  simp [List.modify_eq_set, hx]

theorem Rep.setValue (h : Rep d t x) (hw : writable t i = true) (v : Val) (hv : v.kind ≠ .owner) :
    Rep d (t.set i v.kind) (putValue x i v) := by
  cases ht : t[i]? with
  | none => simp [writable,ht] at hw
  | some k =>
    obtain ⟨r,hx,hk⟩ := h.slotAt ht
    have empty (v : Val) (ok : v.kind ≠ .owner) : v.liveEpochs = [] := by
      cases v <;> simp_all [Val.kind,Val.liveEpochs]
    have src : r.val.kind ≠ .owner := by simpa [writable,ht,hk] using hw
    have acct : Accounted {r with val := v} := by
      simpa [Accounted,empty v hv,empty r.val src] using h.rowAccounted hx
    rw [putValue,modify_eq_set_of_slot hx]
    exact h.setRow (fresh := {r with val := v}) hx rfl acct

theorem Rep.setWord (h : Rep d t x) (hw : writable t i = true) (v : Word) :
    Rep d (t.set i .word) (putWord x i v) :=
  h.setValue hw (.word v) (by simp [Val.kind])

theorem initial_rep (n : Nat) : Rep (List.range n) (List.replicate n .vacant) (initial n) := by
  refine ⟨?_, ?_, List.nodup_range, ?_⟩
  · simp [shape, initial, Row.empty, Val.kind, Function.comp_def, List.map_const']
  · simp [banks, initial, Row.empty, Function.comp_def]
  · intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact empty_accounted a

theorem Rep.partition {k d t l v x g} (split : rules.split k t = some (l, v))
    (h : model.rep d t x g) (_ : model.world g) :
    ∃ y z a b, runtime.split k x = some (y, z) ∧ model.family k d a b ∧
        model.rep a l y g ∧ model.rep b v z g := by
  change Rep d t x at h
  have len : x.length = t.length := by rw [← h.typed]; simp [shape]
  by_cases hk : k ≤ t.length
  · obtain ⟨rfl, rfl⟩ : t.take k = l ∧ t.drop k = v := by
      simpa [rules, divide, hk] using split
    have join : banks (x.take k) ++ banks (x.drop k) = banks x := by simp [banks]
    have nd := h.bankPerm.nodup_iff.mpr h.unique
    rw [← join] at nd
    have both := List.pairwise_append.mp nd
    refine ⟨x.take k, x.drop k, banks (x.take k), banks (x.drop k), ?_, ?_, ?_, ?_⟩
    · simp [runtime, divide, len, hk]
    · exact ⟨join ▸ h.bankPerm.symm, h.unique⟩
    · refine ⟨?_, .refl _, both.1, fun r hr => h.accounted r ((List.take_sublist k x).subset hr)⟩
      simp [shape, ← h.typed]
    · refine ⟨?_, .refl _, both.2.1, fun r hr => h.accounted r ((List.drop_sublist k x).subset hr)⟩
      simp [shape, ← h.typed]
  · simp [rules, divide, hk] at split

theorem Rep.recombine {k d a b l v t x y g} (join : rules.join k l v = some t)
    (fam : model.family k d a b) (hl : model.rep a l x g) (hr : model.rep b v y g)
    (_ : model.world g) :
    ∃ z, runtime.join k x y = some z ∧ model.rep d t z g := by
  change Family k d a b at fam
  change Rep a l x at hl
  change Rep b v y at hr
  obtain rfl : l ++ v = t := Option.some.inj join
  refine ⟨x ++ y, rfl, ?_, ?_, fam.2, ?_⟩
  · simp [shape, ← hl.typed, ← hr.typed]
  · simpa [banks] using (hl.bankPerm.append hr.bankPerm).trans fam.1.symm
  · intro r hm
    exact (List.mem_append.mp hm).elim (hl.accounted _) (hr.accounted _)

end Vive.System
