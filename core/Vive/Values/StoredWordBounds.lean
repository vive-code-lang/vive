import Vive.Values.StoredWordPlan
import Vive.Values.RangeHistory
import Vive.Values.CopyBytes.Writes

namespace Vive.Values.StoredWord
open Reference

private def Fits (n w : Nat) := n < 2^w
private def Valid (facts : Widths) (s : Slots) := ∀ i w, facts[i]? = some w → Fits (Range.word s i) w

private theorem widen (fit : Fits n a) (le : a ≤ b) : Fits n b :=
  Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right Nat.zero_lt_two le)

private theorem width_fits (n : Nat) : Fits n (width n) := by
  by_cases zero : n = 0
  · subst n; simp [Fits,width]
  · simpa [width, zero, Fits] using (Nat.lt_log2_self (n := n))

private theorem min_fits (left : Fits n x) (right : Fits n y) : Fits n (min x y) := by
  rcases Nat.le_total x y with h | h
  · simpa [Nat.min_eq_left h] using left
  · simpa [Nat.min_eq_right h] using right

private theorem word_fits (s : Slots) (i : Nat) : Fits (Range.word s i) 64 :=
  UInt64.toNat_lt _

private theorem arg_fits (valid : Valid facts s) (read : readArg s a = .ok x) :
    Fits x.toNat (argWidth facts a) := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok x at read
    cases read
    exact width_fits _
  | reg i =>
    cases found : facts[i]? with
    | none => simpa [argWidth, found, Fits] using x.toNat_lt
    | some w => simpa [argWidth, found, Range.seen read] using valid i w found

private theorem literal_left (cmp : Cmp) (k v : UInt64) :
    v.toNat ≤ upper cmp true (cmp.eval k v) k.toNat := by
  have bound := v.toNat_lt
  cases edge : cmp.eval k v <;> cases cmp <;>
    simp_all [Cmp.eval,upper,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

private theorem literal_right (cmp : Cmp) (k v : UInt64) :
    v.toNat ≤ upper cmp false (cmp.eval v k) k.toNat := by
  have bound := v.toNat_lt
  cases edge : cmp.eval v k <;> cases cmp <;>
    simp_all [Cmp.eval,upper,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

private theorem bin_fits (valid : Valid facts s) (ra : readArg s a = .ok x)
    (rb : readArg s b = .ok y) : Fits (fn.eval x y).toNat (binWidth facts fn a b) := by
  have hx := arg_fits valid ra
  have hy := arg_fits valid rb
  have wide : Fits (fn.eval x y).toNat 64 := UInt64.toNat_lt _
  cases fn with
  | band =>
    apply min_fits
    · simpa [Fits,Bin.eval,UInt64.toNat_and,Nat.and_comm] using Nat.and_lt_two_pow y.toNat hx
    · simpa [Fits,Bin.eval,UInt64.toNat_and] using Nat.and_lt_two_pow x.toNat hy
  | bor =>
    exact UInt64.toNat_or x y ▸ Nat.or_lt_two_pow (widen hx (Nat.le_max_left ..)) (widen hy (Nat.le_max_right ..))
  | xor =>
    exact UInt64.toNat_xor x y ▸ Nat.xor_lt_two_pow (widen hx (Nat.le_max_left ..)) (widen hy (Nat.le_max_right ..))
  | add =>
    apply min_fits wide
    have h₁ := widen hx (Nat.le_max_left (argWidth facts a) (argWidth facts b))
    have h₂ := widen hy (Nat.le_max_right (argWidth facts a) (argWidth facts b))
    change (x+y).toNat < _
    rw [UInt64.toNat_add]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    simp only [Fits] at h₁ h₂
    rw [Nat.pow_succ]
    omega
  | mul =>
    apply min_fits wide
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
      (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _))
  | shl =>
    cases b with
    | reg => exact wide
    | lit k =>
      change Except.ok k = Except.ok y at rb
      cases rb
      apply min_fits wide
      simp only [Fits,Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod,
        Nat.shiftLeft_eq,Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _))
  | shr =>
    cases b with
    | reg j =>
      change (x >>> (y % 64)).toNat < _
      rw [UInt64.toNat_shiftRight]
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hx
    | lit k =>
      change Except.ok k = Except.ok y at rb
      cases rb
      simp only [Fits,binWidth,Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.reduceToNat,
        Nat.mod_mod,Nat.shiftRight_eq_div_pow]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact widen hx (by omega)
  | order => simp only [Fits,Bin.eval,binWidth]; split <;> first | decide | (split <;> decide)
  | sub =>
    cases a with
    | reg => exact wide
    | lit k =>
      change Except.ok k = Except.ok x at ra
      cases ra
      simp only [binWidth]
      split
      · rename_i noWrap
        change (x-y).toNat < _
        have fit : y.toNat < 2^(argWidth facts b) := hy
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        exact Nat.lt_of_le_of_lt (Nat.sub_le ..) hx
      · exact wide
  | ashr => exact wide
  | mulHi => exact wide

private theorem learned_sound (valid : Valid facts s) (raw : runOp policy s m op = .ok out)
    (chosen : learned facts op out.ok = some (slot,w)) : Fits (Range.word out.slots slot) w := by
  cases op <;> try contradiction
  case cmp cmp a b =>
    obtain ⟨same,x,y,left,right,edge⟩ := Range.cmp_values raw
    cases a <;> cases b <;> simp [learned] at chosen
    case lit.reg k j =>
      obtain ⟨rfl,rfl⟩ := chosen
      change Except.ok k = Except.ok x at left
      cases left
      rw [same, Range.seen right, edge]
      exact min_fits (arg_fits valid right) (Nat.lt_of_le_of_lt (literal_left ..) (width_fits _))
    case reg.lit j k =>
      obtain ⟨rfl,rfl⟩ := chosen
      change Except.ok k = Except.ok y at right
      cases right
      rw [same, Range.seen left, edge]
      exact min_fits (arg_fits valid left) (Nat.lt_of_le_of_lt (literal_right ..) (width_fits _))
  case set d a =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,read,done⟩ := bind_ok raw
    cases done
    exact Nat.lt_of_le_of_lt (Range.set_word_le _ _) (arg_fits valid read)
  case bin fn d a b =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,left,more⟩ := bind_ok raw
    obtain ⟨y,right,done⟩ := bind_ok more
    cases done
    exact Nat.lt_of_le_of_lt (Range.set_word_le _ _) (bin_fits valid left right)
  case select fn d a b yes no =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
    obtain ⟨x,_,more⟩ := bind_ok raw
    obtain ⟨y,_,more⟩ := bind_ok more
    obtain ⟨v,read,done⟩ := bind_ok more
    cases done
    apply Nat.lt_of_le_of_lt (Range.set_word_le _ _)
    split at read
    · exact widen (arg_fits valid read) (Nat.le_max_left ..)
    · exact widen (arg_fits valid read) (Nat.le_max_right ..)

private theorem transfer_sound (valid : Valid facts s)
    (known : ∀ i w, learned facts op ok = some (i,w) → Fits (Range.word t i) w)
    (keeps : ∀ i, ((⟨i,i,i⟩ : Range.Rule).effect ok op).sameLimit → Range.word t i = Range.word s i) :
    Valid (transfer facts op ok) t := by
  intro i w hit
  simp only [transfer,Array.getElem?_mapIdx] at hit
  cases found : facts[i]? with
  | none => simp [found] at hit
  | some prior =>
    simp only [found,Option.map,Option.some.injEq] at hit
    subst w
    have survive : (Range.writtenSlots ok op).any (!·.contains i) =
        ((⟨i,i,i⟩ : Range.Rule).effect ok op).sameLimit := by
      cases op <;> simp [Range.Rule.effect,Range.Rule.writes,Range.writtenSlots]
    have kept : Fits (Range.word t i) (if (Range.writtenSlots ok op).any (!·.contains i) then prior else 64) := by
      split
      · rename_i h
        rw [keeps i (survive ▸ h)]
        exact valid i prior found
      · exact word_fits _ _
    cases picked : learned facts op ok with
    | none => simpa [picked] using kept
    | some pair =>
      obtain ⟨j,v⟩ := pair
      by_cases eq : j = i
      · subst j
        simpa [picked] using known i v picked
      · simpa [picked,eq] using kept

private theorem call_valid (valid : Valid facts s) (other : ∀ i, i ∉ args → t[i]? = s[i]?) :
    Valid (transfer facts (.call name types args windows) ok) t :=
  transfer_sound valid (by intros; contradiction) (fun _ => (Range.writes other).2.2.1)

private theorem arrival_valid (valid : Valid facts s) : Valid (arrival pc dst facts) s := by
  unfold arrival
  split
  · intro i w hit
    simp only [Array.getElem?_map] at hit
    cases h : facts[i]? with
    | none => simp [h] at hit
    | some bits =>
      simp [h] at hit
      rw [← hit]
      apply widen (valid i bits h)
      unfold loopWidth
      repeat' split
      all_goals omega
  · exact valid

private theorem edge_sound (valid : Valid facts s) (step : Range.RawStep proc policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges proc pc facts ∧ Valid out t := by
  cases step with
  | jump atPC => exact ⟨arrival pc dst facts,by simp [edges,atPC],arrival_valid valid⟩
  | @op m instr out yes no atPC raw =>
    refine ⟨arrival pc (if out.ok then yes else no) _,?_,arrival_valid (transfer_sound valid
      (fun _ _ => learned_sound valid raw) (fun i => (Range.run_permits ⟨i,i,i⟩ raw).2.2.1))⟩
    cases e : out.ok <;> simp [edges,atPC,e]
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨arrival pc dst (transfer facts (.call name types args (w::ws)) false),by simp [edges,atPC],
      arrival_valid (call_valid valid (fun _ _ => rfl))⟩
  | @call yes no args name types windows atPC ok returned =>
    refine ⟨arrival pc (if ok then yes else no) (transfer facts (.call name types args windows) ok),?_,
      arrival_valid (call_valid valid (Range.call_other _ returned _))⟩
    cases ok <;> simp [edges,atPC]

private theorem join_valid (right : Valid r s) : Valid (join l r) s := by
  intro i w found
  simp only [join,Array.getElem?_zipWith] at found
  cases hl : l[i]? <;> cases hr : r[i]? <;> simp [hl,hr] at found
  subst w
  exact widen (right _ _ hr) (Nat.le_max_right ..)

private theorem register_width (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.bits? pc j = some bits) (value : readArg s (.reg j) = .ok w) : Fits w.toNat bits := by
  cases plan with
  | none => contradiction
  | some c =>
    obtain ⟨start,trace⟩ := reach.history
    have initialOK : Valid (entry proc) start := by
      intro i bits found
      simp [entry,Array.getElem?_replicate] at found
      rw [← found.2]
      exact word_fits _ _
    obtain ⟨facts,found,correct⟩ := Optimize.facts_on_visit c.closed initialOK
      (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) edge_sound (Range.history_visit trace)
    change (c.table[pc]?).join = some facts at found
    change ((c.table[pc]?).join.bind fun fs => fs[j]?) = some bits at hit
    rw [found] at hit
    simpa [Range.seen value] using correct j bits hit

/-- A reachable word has the compiler's upper bound after any loop backedge,
    refused window or ordinary call return. -/
theorem Plan.upper_bound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok w at value
    cases value
    exact Nat.le_of_eq (Option.some.inj hit)
  | reg j =>
    cases found : plan.bits? pc j with
    | none => simp [Plan.upper?,found] at hit
    | some bits =>
      simp [Plan.upper?,found] at hit
      have fit := register_width plan reach found value
      unfold Fits at fit
      omega

theorem Plan.value_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc arg layout = true) (value : readArg s arg = .ok w) : w ≤ layout.maxValue := by
  cases arg with
  | lit => contradiction
  | reg j =>
    cases found : plan.bits? pc j with
    | none => simp [Plan.admits,found] at hit
    | some bits =>
      simp [Plan.admits,found] at hit
      have final := widen (register_width plan reach found value) hit
      have maxValue : layout.maxValue.toNat + 1 = 2^(8*layout.bytes) := by cases layout <;> decide
      exact UInt64.le_iff_toNat_le.mpr (by unfold Fits at final; omega)

end Vive.Values.StoredWord
