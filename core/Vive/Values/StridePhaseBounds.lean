import Vive.Values.StridePairBounds
import Init.Data.BitVec.Bitblast

/-! Proofs for finite merges of two strided cursors. The word lemmas cover the
    wrapping mask shortcut, while the integer proofs track bounded cursors,
    counts and the last write on all original scalar paths. -/
namespace Vive.Values.StridePairs

/-- Locate the first set bit, using the word width when the word is zero. -/
private theorem firstBit (x : BitVec w) (n : Nat) :
    ∃ k, k ≤ n ∧ (∀ j < k, x.getLsbD j = false) ∧ (k = n ∨ x.getLsbD k = true) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, by omega, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k, le, lower, last⟩ := ih
    rcases last with rfl | set
    · cases bit : x.getLsbD k with
      | false =>
        refine ⟨k+1, Nat.le_refl _, ?_, Or.inl rfl⟩
        intro j hj
        by_cases eq : j = k
        · simpa [eq] using bit
        · exact lower j (by omega)
      | true => exact ⟨k, by omega, lower, Or.inr bit⟩
    · exact ⟨k, by omega, lower, Or.inr set⟩

/-- A word and its negation share only their lowest set bit. -/
private theorem lowUnit (x : BitVec w) (lower : ∀ j < k, x.getLsbD j = false)
    (last : k = w ∨ x.getLsbD k = true) :
    x &&& -x = BitVec.twoPow w k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and,BitVec.getLsbD_neg,BitVec.getLsbD_twoPow]
  by_cases before : i < k
  · simp [lower i before, show k ≠ i by omega]
  by_cases same : i = k
  · subst i
    have set := last.resolve_left (by omega)
    have noLower : ¬ ∃ j < k, x.getLsbD j = true := by
      rintro ⟨j,hj,v⟩
      simp [lower j hj] at v
    simp [hi,set,noLower]
  · have below : k < i := by omega
    have set := last.resolve_left (by omega)
    have hit : ∃ j < i, x.getLsbD j = true := ⟨k,below,set⟩
    simp [hi,hit,Ne.symm same]

/-- The corresponding low bits of both pitches are zero. -/
private theorem maskWidth (p q : BitVec 64) :
    ∃ k, k ≤ 64 ∧ ((p ||| q) &&& -(p ||| q)) = BitVec.twoPow 64 k ∧
      p.setWidth k = 0 ∧ q.setWidth k = 0 := by
  obtain ⟨k,hk,low,last⟩ := firstBit (p ||| q) 64
  refine ⟨k,hk,lowUnit _ low last,?_,?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    have bits := low j hj <;>
    simp only [BitVec.getLsbD_or,Bool.or_eq_false_iff] at bits <;>
    simp [hj,bits.1,bits.2]

/-- Masking reads the same low bits as truncating the word to that width. -/
private theorem maskedNat (x : BitVec 64) (h : k ≤ 64) :
    (x &&& (BitVec.twoPow 64 k - 1)).toNat = (x.setWidth k).toNat := by
  have le : 2^k ≤ 2^64 := Nat.pow_le_pow_right (by decide) h
  have pos := Nat.two_pow_pos k
  have mask : (BitVec.twoPow 64 k - 1).toNat = 2^k-1 := by
    rw [BitVec.toNat_sub,BitVec.toNat_twoPow]
    change (2^64 - 1 + 2^k % 2^64) % 2^64 = 2^k-1
    omega
  rw [BitVec.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth]

private theorem lowSub (x y : BitVec 64) (h : k ≤ 64) :
    (x-y).setWidth k = x.setWidth k - y.setWidth k := by
  rw [←BitVec.add_neg_eq_sub,BitVec.setWidth_add _ _ h,BitVec.BitVec.setWidth_neg_of_le h,
    BitVec.add_neg_eq_sub]

/-- Advancing either word preserves the gap under the emitted low-bit mask. -/
theorem mask_invariant (a b p q : BitVec 64) :
    let step := p ||| q
    let mask := (step &&& -step) - 1
    ((b - (a+p)) &&& mask) = ((b-a) &&& mask) ∧
    (((b+q) - a) &&& mask) = ((b-a) &&& mask) := by
  obtain ⟨k,h,unit,p0,q0⟩ := maskWidth p q
  dsimp only
  rw [unit]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [maskedNat _ h,maskedNat _ h] <;>
    simp only [lowSub _ _ h,BitVec.setWidth_add _ _ h,p0,q0] <;> simp

theorem mask_reverse (a b p q : BitVec 64) :
    let step := p ||| q
    let unit := step &&& -step
    let mask := unit - 1
    let dist := (b-a) &&& mask
    dist ≠ 0 → ((a-b) &&& mask) = unit - dist := by
  obtain ⟨k,h,unit,_,_⟩ := maskWidth p q
  dsimp only
  rw [unit]
  intro nonzero
  let d := (b-a).setWidth k
  have dist := maskedNat (b-a) h
  have pos : 0#k < d := by
    change 0 < d.toNat
    by_cases zero : d.toNat = 0
    · exfalso
      apply nonzero
      apply BitVec.eq_of_toNat_eq
      rw [dist]
      exact zero
    · omega
  have rev : a-b = -(b-a) := by
    rw [BitVec.neg_sub,BitVec.add_comm,BitVec.add_neg_eq_sub]
  apply BitVec.eq_of_toNat_eq
  rw [maskedNat _ h,rev,BitVec.BitVec.setWidth_neg_of_le h,BitVec.toNat_neg_of_pos pos,
    BitVec.toNat_sub,BitVec.toNat_twoPow,dist]
  have limit : 2^k ≤ 2^64 := Nat.pow_le_pow_right (by decide) h
  have below := d.isLt
  change 2^k-d.toNat = (2^64-d.toNat+(2^k%2^64))%2^64
  change 0 < d.toNat at pos
  omega

private theorem bounded_mask_guard (a b w mask : BitVec 64) (head : a ≤ b) :
    (w ≤ (b-a) &&& mask → a+w ≤ b) ∧ (w < (b-a) &&& mask → a+w < b) := by
  have delta := BitVec.toNat_sub_of_le head
  have cap : ((b-a) &&& mask).toNat ≤ (b-a).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  have rhs := b.isLt
  change a.toNat ≤ b.toNat at head
  constructor
  · intro size
    change w.toNat ≤ ((b-a) &&& mask).toNat at size
    change (a+w).toNat ≤ b.toNat
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  · intro size
    change w.toNat < ((b-a) &&& mask).toNat at size
    change (a+w).toNat < b.toNat
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

theorem mask_guards (a b p q w z : BitVec 64) :
    let step := p ||| q
    let unit := step &&& -step
    let dist := (b-a) &&& (unit-1)
    dist ≠ 0 → unit ≠ 0 →
      (a ≤ b → w ≤ dist → a+w ≤ b) ∧ (a ≤ b → w < dist → a+w < b) ∧
      (b < a → z ≤ unit-dist → b+z ≤ a) ∧ (b < a → z < unit-dist → b+z < a) := by
  dsimp only
  intro nonzero _
  let mask := ((p ||| q) &&& -(p ||| q)) - 1
  have rev := mask_reverse a b p q nonzero
  refine ⟨fun head => (bounded_mask_guard a b w mask head).1,
    fun head => (bounded_mask_guard a b w mask head).2,?_,?_⟩
  · intro head width
    exact (bounded_mask_guard b a z mask (Nat.le_of_lt head)).1 (by rwa [show (a-b) &&& mask = _ from rev])
  · intro head width
    exact (bounded_mask_guard b a z mask (Nat.le_of_lt head)).2 (by rwa [show (a-b) &&& mask = _ from rev])

/-- The oriented gap between two residue classes. -/
def phaseGap (a b unit : Nat) : Int := ((b : Int) - a) % unit

private theorem gap_residues (a b unit : Nat) :
    phaseGap a b unit = phaseGap (a % unit) (b % unit) unit := by
  unfold phaseGap
  rw [← Int.ofNat_mod_ofNat, ← Int.ofNat_mod_ofNat, Int.emod_sub_emod, Int.sub_emod_emod]

private theorem reverse_gap {a b unit d : Nat} (pos : 0 < d) (lt : d < unit)
    (forward : phaseGap a b unit = d) : phaseGap b a unit = (unit : Int) - d := by
  unfold phaseGap at *
  rw [show (a : Int) - b = -((b : Int) - a) by omega, Int.neg_emod_eq_sub_emod,
      ← Int.sub_emod_emod, forward, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem word_guard (strict : Bool) {x y width : Nat} {d : Int}
    (ord : x ≤ y) (phase : phaseGap x y unit = d) (small : d < unit)
    (fits : if strict then (width : Int) < d else (width : Int) ≤ d) :
    before strict (endpoint x width) y := by
  have distance : d ≤ (y : Int) - x := by
    by_cases h : d ≤ (y : Int) - x
    · exact h
    · unfold phaseGap at phase
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at phase
      omega
  have wrap := Nat.mod_le (x + width) UInt64.size
  cases strict <;> simp [before,endpoint] at * <;> omega

private theorem left_guard (s : Shape) {unit d : Nat} (small : d < unit)
    (width : before s.leftStrict s.leftWidth d) (head : x ≤ y)
    (phase : phaseGap x y unit = d) : before s.leftStrict (endpoint x s.leftWidth) y := by
  apply word_guard s.leftStrict head phase (by omega)
  unfold before at width
  split <;> rename_i h <;> simp [h] at width ⊢ <;> omega

private theorem right_guard (s : Shape) {unit d : Nat} (pos : 0 < d) (small : d < unit)
    (width : before s.rightStrict s.rightWidth (unit-d)) (head : y < x)
    (phase : phaseGap x y unit = d) : before s.rightStrict (endpoint y s.rightWidth) x := by
  apply word_guard s.rightStrict (by omega) (reverse_gap pos small phase) (by omega)
  unfold before at width
  split <;> rename_i h <;> simp [h] at width ⊢ <;> omega

/-- The power-of-two certificate is stable when a word wraps. For an odd
    divisor the last remaining head must fit before a terminal shortcut. -/
def CursorRoom (unit x step count : Nat) : Prop :=
  unit ∣ UInt64.size ∨ x + (count - 1) * step < UInt64.size

private theorem next_room {unit x step n : Nat} (h : CursorRoom unit x step (n+2)) :
    CursorRoom unit (endpoint x step) step (n+1) := by
  rcases h with h | h
  · exact Or.inl h
  · right
    rw [show n+2-1 = n+1 by omega,Nat.succ_mul] at h
    rw [show n+1-1 = n by omega]
    have bound := Nat.mod_le (x+step) UInt64.size
    unfold endpoint
    omega

private theorem step_residue {unit x step n : Nat} (whole : unit ∣ step)
    (room : CursorRoom unit x step (n+2)) : endpoint x step % unit = x % unit := by
  have plain : (x+step) % unit = x % unit := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd whole,Nat.add_zero,Nat.mod_mod]
  unfold endpoint
  rcases room with wrap | fit
  · rwa [Nat.mod_mod_of_dvd _ wrap]
  · rw [show n+2-1 = n+1 by omega,Nat.succ_mul] at fit
    rw [Nat.mod_eq_of_lt (show x+step < UInt64.size by omega), plain]

/-- The first failing comparison never runs on the separated trace. A count
    reaching zero branches without advancing that cursor on the final turn. -/
inductive Exhausts (s : Shape) : Point → Nat → Nat → Bool → Prop where
  | leftEnd (head : p.left ≤ p.right) (pass : before s.leftStrict (endpoint p.left s.leftWidth) p.right) :
      Exhausts s p 1 m true
  | rightEnd (head : p.right < p.left) (pass : before s.rightStrict (endpoint p.right s.rightWidth) p.left) :
      Exhausts s p n 1 false
  | leftStep (head : p.left ≤ p.right) (pass : before s.leftStrict (endpoint p.left s.leftWidth) p.right)
      (tail : Exhausts s ⟨endpoint p.left s.leftStep,p.right⟩ (n+1) m side) :
      Exhausts s p (n+2) m side
  | rightStep (head : p.right < p.left) (pass : before s.rightStrict (endpoint p.right s.rightWidth) p.left)
      (tail : Exhausts s ⟨p.left,endpoint p.right s.rightStep⟩ n (m+1) side) :
      Exhausts s p n (m+2) side

/-- The guards suffice for every reachable head. Each turn consumes one
    count until either original exhaustion edge executes. -/
theorem separated_exhausts (s : Shape) (unit d : Nat) (gpos : 0 < d) (gs : d < unit)
    (leftWidth : before s.leftStrict s.leftWidth d)
    (rightWidth : before s.rightStrict s.rightWidth (unit-d))
    (leftStep : unit ∣ s.leftStep) (rightStep : unit ∣ s.rightStep)
    (p : Point) (n m : Nat) (np : n > 0) (mp : m > 0)
    (leftRoom : CursorRoom unit p.left s.leftStep n) (rightRoom : CursorRoom unit p.right s.rightStep m)
    (phase : phaseGap p.left p.right unit = d) : ∃ side, Exhausts s p n m side := by
  have leftGuard := fun head => left_guard s gs leftWidth head phase
  have rightGuard := fun head => right_guard s gpos gs rightWidth head phase
  by_cases head : p.left ≤ p.right
  · cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact ⟨true,.leftEnd head (leftGuard head)⟩
      | succ n =>
        have eq := step_residue leftStep leftRoom
        have next : phaseGap (endpoint p.left s.leftStep) p.right unit = d := by
          rw [gap_residues,eq,← gap_residues,phase]
        obtain ⟨side,tail⟩ := separated_exhausts s unit d gpos gs leftWidth rightWidth leftStep rightStep
          ⟨endpoint p.left s.leftStep,p.right⟩ (n+1) m (by omega) mp (next_room leftRoom) rightRoom next
        exact ⟨side,.leftStep head (leftGuard head) tail⟩
  · have right : p.right < p.left := by omega
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact ⟨false,.rightEnd right (rightGuard right)⟩
      | succ m =>
        have eq := step_residue rightStep rightRoom
        have next : phaseGap p.left (endpoint p.right s.rightStep) unit = d := by
          rw [gap_residues,eq,← gap_residues,phase]
        obtain ⟨side,tail⟩ := separated_exhausts s unit d gpos gs leftWidth rightWidth leftStep rightStep
          ⟨p.left,endpoint p.right s.rightStep⟩ n (m+1) np (by omega) leftRoom (next_room rightRoom) next
        exact ⟨side,.rightStep right (rightGuard right) tail⟩
termination_by n+m
decreasing_by all_goals omega

/-- Number of heads strictly before a cut in a strictly increasing grid. -/
def turnsBefore (x step cut : Nat) := if x < cut then 1 + (cut - 1 - x) / step else 0

theorem before_rank (positive : 0 < step) :
    i < turnsBefore x step cut ↔ x + i*step < cut := by
  unfold turnsBefore
  split
  · rename_i low
    have eq : i ≤ (cut-1-x)/step ↔ i*step ≤ cut-1-x := Nat.le_div_iff_mul_le positive
    constructor
    · intro before
      have limit := eq.mp (show i ≤ (cut-1-x)/step by omega)
      omega
    · intro below
      have limit := eq.mpr (show i*step ≤ cut-1-x by omega)
      omega
  · omega

theorem rank_at_last (positive : 0 < step) :
    turnsBefore x step (x + k*step) = k := by
  let rank := turnsBefore x step (x + k*step)
  by_cases high : k < rank
  · have h := (before_rank positive).mp high
    omega
  · by_cases low : rank < k
    · have lt := Nat.mul_lt_mul_of_pos_right low positive
      have self : rank < rank := (before_rank positive).mpr (by omega)
      omega
    · omega

private theorem gap_step_left (h : unit ∣ s) : phaseGap (x+s) y unit = phaseGap x y unit := by
  have eq : (x+s) % unit = x % unit := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod]
  rw [gap_residues,eq,← gap_residues]

private theorem gap_step_right (h : unit ∣ s) : phaseGap x (y+s) unit = phaseGap x y unit := by
  have eq : (y+s) % unit = y % unit := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod]
  rw [gap_residues,eq,← gap_residues]

/-- The two ranks describe precisely the scalar merge before the cut.
    Both the next cursors and the numbers of counter decrements are exact. -/
theorem merge_before (s : Shape) (unit d cut : Nat) (pos : 0 < d) (small : d < unit)
    (leftWidth : before s.leftStrict s.leftWidth d)
    (rightWidth : before s.rightStrict s.rightWidth (unit-d))
    (leftStep : unit ∣ s.leftStep) (rightStep : unit ∣ s.rightStep)
    (p : Point) (a b : Nat) (phase : phaseGap p.left p.right unit = d)
    (left : ∀ j, j < a ↔ p.left+j*s.leftStep < cut)
    (right : ∀ j, j < b ↔ p.right+j*s.rightStep < cut)
    (al : p.left + a*s.leftStep < UInt64.size) (bl : p.right + b*s.rightStep < UInt64.size) :
    ∃ events, Path s (UInt64.size-1) p events ⟨p.left+a*s.leftStep,p.right+b*s.rightStep⟩ ∧
      visits true events = a ∧ visits false events = b := by
  have la := left 0
  have rb := right 0
  simp only [Nat.zero_mul,Nat.add_zero] at la rb
  by_cases empty : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := empty
    simp only [Nat.zero_mul,Nat.add_zero] at al bl ⊢
    exact ⟨[],.stop (by omega) (by omega),rfl,rfl⟩
  by_cases head : p.left ≤ p.right
  · have moving : a > 0 := by omega
    cases a with
    | zero => omega
    | succ n =>
      have pass := left_guard s small leftWidth head phase
      have eq (j : Nat) : p.left+s.leftStep+j*s.leftStep = p.left+(j+1)*s.leftStep := by
        rw [Nat.succ_mul]; omega
      have fits : endpoint p.left s.leftWidth ≤ UInt64.size-1 := by
        have bound := Nat.mod_lt (p.left+s.leftWidth) (show 0 < UInt64.size by decide)
        unfold endpoint; omega
      obtain ⟨log,path,lc,rc⟩ := merge_before s unit d cut pos small leftWidth rightWidth leftStep rightStep
        ⟨p.left+s.leftStep,p.right⟩ n b (by simpa only [gap_step_left leftStep] using phase)
        (fun j => by simpa only [eq,Nat.add_lt_add_iff_right] using left (j+1)) right
        (by simpa only [eq] using al) bl
      simp only [eq] at path
      refine ⟨⟨true,endpoint p.left s.leftWidth⟩ :: log, .left head pass fits path, ?_, ?_⟩
      · simpa [visits,List.filter_cons] using congrArg Nat.succ lc
      · simpa [visits,List.filter_cons] using rc
  · have moving : b > 0 := by omega
    cases b with
    | zero => omega
    | succ n =>
      have pass := right_guard s pos small rightWidth (by omega) phase
      have eq (j : Nat) : p.right+s.rightStep+j*s.rightStep = p.right+(j+1)*s.rightStep := by
        rw [Nat.succ_mul]; omega
      have fits : endpoint p.right s.rightWidth ≤ UInt64.size-1 := by
        have bound := Nat.mod_lt (p.right+s.rightWidth) (show 0 < UInt64.size by decide)
        unfold endpoint; omega
      obtain ⟨log,path,lc,rc⟩ := merge_before s unit d cut pos small leftWidth rightWidth leftStep rightStep
        ⟨p.left,p.right+s.rightStep⟩ a n (by simpa only [gap_step_right rightStep] using phase)
        left (fun j => by simpa only [eq,Nat.add_lt_add_iff_right] using right (j+1))
        al (by simpa only [eq] using bl)
      simp only [eq] at path
      refine ⟨⟨false,endpoint p.right s.rightWidth⟩ :: log, .right (by omega) pass fits path, ?_, ?_⟩
      · simpa [visits,List.filter_cons] using lc
      · simpa [visits,List.filter_cons] using congrArg Nat.succ rc
termination_by a+b
decreasing_by all_goals omega

/-- Follow writes to one endpoint or to a word shared by both arms. -/
def lastWrite (side : Option Bool) (value : Nat) : List Turn → Nat
  | [] => value
  | t :: ts => lastWrite side (if side.all (· == t.left) then t.endpoint else value) ts

private theorem visits_left (t : Nat) (ts : List Turn) :
    visits true (⟨true,t⟩ :: ts) = visits true ts+1 ∧
    visits false (⟨true,t⟩ :: ts) = visits false ts := by simp [visits,List.filter_cons]
private theorem visits_right (t : Nat) (ts : List Turn) :
    visits true (⟨false,t⟩ :: ts) = visits true ts ∧
    visits false (⟨false,t⟩ :: ts) = visits false ts+1 := by simp [visits,List.filter_cons]

/-- A moved side's last write comes from its previous head. An untouched
    side keeps the incoming value, including on an alternate entry. -/
theorem Path.endpoint_writes (path : Path s hi p log finish) (a b : Nat) :
    lastWrite (some true) a log = (if visits true log = 0 then a else endpoint (finish.left-s.leftStep) s.leftWidth) ∧
    lastWrite (some false) b log = (if visits false log = 0 then b else endpoint (finish.right-s.rightStep) s.rightWidth) := by
  induction path generalizing a b with
  | stop => simp [visits,lastWrite]
  | @left rest finish point _ _ _ next ih =>
    obtain ⟨left,right⟩ := ih (endpoint point.left s.leftWidth) b
    simp [(visits_left ..).1,(visits_left ..).2,lastWrite,Option.all]
    refine ⟨?_,right⟩
    by_cases moved : visits true rest = 0
    · have pos := next.positions.1
      simp [moved] at pos
      simpa [moved,pos] using left
    · simpa [moved] using left
  | @right rest finish point _ _ _ next ih =>
    obtain ⟨left,right⟩ := ih a (endpoint point.right s.rightWidth)
    simp [(visits_right ..).1,(visits_right ..).2,lastWrite,Option.all]
    refine ⟨left,?_⟩
    by_cases moved : visits false rest = 0
    · have pos := next.positions.2
      simp [moved] at pos
      simpa [moved,pos] using right
    · simpa [moved] using right

/-- The last visited right head was strictly below the left cursor. The
    inclusive left arm may instead have visited an equal right cursor. -/
theorem Path.last_heads (path : Path s hi p log finish) :
    (0 < visits true log → finish.left-s.leftStep ≤ finish.right) ∧
    (0 < visits false log → finish.right-s.rightStep < finish.left) := by
  induction path with
  | stop => simp [visits]
  | @left rest finish point head _ _ next ih =>
    simp only [(visits_left ..).1,(visits_left ..).2]
    refine ⟨fun _ => ?_,ih.2⟩
    by_cases moved : 0 < visits true rest
    · exact ih.1 moved
    · have pos := next.positions
      simp [show visits true rest = 0 by omega] at pos
      omega
  | @right rest finish point head _ _ next ih =>
    simp only [(visits_right ..).1,(visits_right ..).2]
    refine ⟨ih.1,fun _ => ?_⟩
    by_cases moved : 0 < visits false rest
    · exact ih.2 moved
    · have pos := next.positions
      simp [show visits false rest = 0 by omega] at pos
      omega

private theorem Path.parts (path : Path s high p (a++b) finish) :
    ∃ mid, Path s high p a mid ∧ Path s high mid b finish := by
  induction a generalizing p with
  | nil =>
    obtain ⟨l,r⟩ := path.start_fits
    exact ⟨p,.stop l r,path⟩
  | cons turn rest ih =>
    cases path with
    | left head pass fit next =>
      obtain ⟨mid,front,tail⟩ := ih next
      exact ⟨mid,.left head pass fit front,tail⟩
    | right head pass fit next =>
      obtain ⟨mid,front,tail⟩ := ih next
      exact ⟨mid,.right head pass fit front,tail⟩

private theorem last_shared (front : List Turn) (last : Turn) (initial : Nat) :
    lastWrite none initial (front ++ [last]) = last.endpoint := by
  induction front generalizing initial with
  | nil => rfl
  | cons t ts ih => exact ih t.endpoint

/-- A shared slot takes the write from the larger last head. The inclusive
    left arm executes first on a tie, so the right arm wins that tie. -/
theorem Path.shared_write (path : Path s hi p log finish) (ran : log ≠ []) (initial : Nat) :
    lastWrite none initial log =
      if 0 < visits true log ∧ (visits false log = 0 ∨ finish.right-s.rightStep < finish.left-s.leftStep)
      then endpoint (finish.left-s.leftStep) s.leftWidth else endpoint (finish.right-s.rightStep) s.rightWidth := by
  obtain empty | ⟨front,last,eq⟩ := List.eq_nil_or_concat log
  · exact False.elim (ran empty)
  rw [List.concat_eq_append] at eq
  subst log
  obtain ⟨mid,prev,one⟩ := path.parts
  rw [last_shared,visits_append,visits_append]
  cases one with
  | left head pass fits tail =>
    cases tail
    have order := prev.last_heads.2
    have side : visits false front = 0 ∨ mid.right-s.rightStep < mid.left := by
      by_cases none : visits false front = 0
      · exact Or.inl none
      · exact Or.inr (order (by omega))
    have l : visits true [⟨true,endpoint mid.left s.leftWidth⟩] = 1 := rfl
    have r : visits false [⟨true,endpoint mid.left s.leftWidth⟩] = 0 := rfl
    simp [l,r,side]
  | right head pass fits tail =>
    cases tail
    have order := prev.last_heads.1
    have opposite : ¬(0 < visits true front ∧ mid.right < mid.left-s.leftStep) := by
      intro h
      have lo := order h.1
      omega
    have l : visits true [⟨false,endpoint mid.right s.rightWidth⟩] = 0 := rfl
    have r : visits false [⟨false,endpoint mid.right s.rightWidth⟩] = 1 := rfl
    simp [l,r,opposite]

/-- Each iteration of the positive word Euclidean loop preserves the common divisor. -/
theorem euclid_word (a b : UInt64) :
    Nat.gcd b.toNat (a % b).toNat = Nat.gcd a.toNat b.toNat := by
  rw [UInt64.toNat_mod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

end Vive.Values.StridePairs

