-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Inputs

/-! Frame growth during materialization. A window retains the original
    word coordinates when its descriptor moves into a temporary slot. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

def At (visible : Proc) (b : Builder) :=
  b.originalArity = visible.slots.length ∧ Homes.cells visible <+: Homes.frame b.slots

theorem At.initial (d : Proc) : At d (Builder.initial d) := by
  simp [At,Builder.initial,Homes.frame,Homes.cells]

private theorem equal {xs ys : List α} (pref : xs <+: ys) (n : xs.length = ys.length) : xs = ys := by
  simpa [n] using List.prefix_iff_eq_take.mp pref

theorem prefix_same (h : Homes.frame a <+: Homes.frame b) (width : a.size = b.size) :
    Homes.frame a = Homes.frame b := equal h (by simpa [Homes.frame] using width)

theorem At.frame (h : At d b) : Homes.cells (b.frame d) = Homes.frame b.slots := by
  unfold Builder.frame
  split
  · rename_i width
    exact equal h.2 (by simpa [Homes.cells,Homes.frame,h.1] using (eq_of_beq width).symm)
  have initial : d.args.map Homes.cell <+: Homes.cells d := by simp [Homes.cells,Proc.slots,List.map_append]
  exact Homes.suffix d.args b.slots (initial.trans h.2)

def Grows (b c : Builder) := c.originalArity = b.originalArity ∧ Homes.frame b.slots <+: Homes.frame c.slots

theorem Grows.refl (b : Builder) : Grows b b := ⟨rfl,by simp⟩

theorem Grows.trans (l : Grows b c) (r : Grows c e) : Grows b e := ⟨r.1.trans l.1,l.2.trans r.2⟩

theorem At.extend (h : At v b) (add : Grows b c) : At v c := ⟨add.1.trans h.1,h.2.trans add.2⟩

theorem literal (done : Builder.literal b d line n = .ok (c,key)) : Grows b c := by
  refine ⟨?_,(Homes.literal (rs := []) done).pref⟩
  unfold Builder.literal at done
  repeat' first | obtain ⟨_,_,done⟩ := bind_ok done | split at done | cases done; rfl

theorem names_width (hit : Vive.Source.Call.bind call name locals arity = .ok names) : names.length = arity := by
  simp only [Vive.Source.Call.bind] at hit
  split at hit <;> try contradiction
  cases hit
  exact eq_of_beq (by assumption)

theorem counted {step : α → σ → Result (ForInStep σ)} {xs : List α} (count : σ → Nat)
    (run : forIn xs init step = .ok out)
    (push : ∀ x a v, step x a = .ok v → ∃ b, v = .yield b ∧ count b = count a + 1) :
    count out = count init + xs.length := by
  induction xs generalizing init with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,m,run⟩ := bind_ok run
    obtain ⟨_,rfl,change_⟩ := push _ _ _ m
    rw [ih run,change_,List.length_cons]
    omega

/-- The base of a descriptor may be a freshly allocated temporary,
    while both coordinates name slots in the preceding frame. -/
def Available (base : Homes.Frame) (size : Nat) (a : Actual) :=
  a.1 < size ∧ ∀ w, a.2 = some w → Word base w.start ∧ Word base w.count

theorem Available.weaken (use_ : Available slots n a) (le : n ≤ m) : Available slots m a :=
  ⟨Nat.lt_of_lt_of_le use_.1 le,use_.2⟩

theorem Available.bounds (use_ : Available base n a) (pref : base <+: final_) (size : n = final_.length) :
    Bounds final_ a := ⟨size ▸ use_.1,fun w p => ⟨(use_.2 w p).1.extend pref,(use_.2 w p).2.extend pref⟩⟩

theorem fill {step : (Operand × Slot) × Nat → σ → Result (ForInStep σ)}
    (inv : σ → Prop) (size : σ → Nat) (items : σ → Array Actual)
    (init_ : inv init) (ins : Inputs base pos ops) (width : ops.length = fs.length)
    (run : forIn ((ops.zip fs).zipIdx pos) init step = .ok out)
    (push : ∀ op formal j a v, inv a → Pending base j op → step ((op,formal),j) a = .ok v →
      ∃ b x, v = .yield b ∧ inv b ∧ size a ≤ size b ∧ items b = (items a).push x ∧
        Located j x formal ∧ Available base (size b) x) :
    inv out ∧ size init ≤ size out ∧ ∃ xs, (items out).toList = (items init).toList ++ xs ∧
      Sequence pos xs fs ∧ ∀ x ∈ xs, Available base (size out) x := by
  induction ins generalizing fs init with
  | nil =>
    cases fs <;> try contradiction
    cases run
    exact ⟨init_,Nat.le_refl _,[],(List.append_nil _).symm,.nil,by simp⟩
  | @cons k op more hold later ih =>
    cases fs with
    | nil => contradiction
    | cons s fs =>
      change forIn (((op,s),k)::(more.zip fs).zipIdx (k+1)) init step = _ at run
      rw [List.forIn_cons] at run
      obtain ⟨_,made,rest⟩ := bind_ok run
      obtain ⟨b,x,rfl,checked,old,suffix,at_,bound⟩ := push op s k init _ init_ hold made
      obtain ⟨last,after,xs,join,seq,all⟩ := ih checked (Nat.succ.inj width) rest
      exact ⟨last,Nat.le_trans old after,x::xs,by rw [join,suffix]; simp,
        .cons at_ seq,List.forall_mem_cons.mpr ⟨bound.weaken after,all⟩⟩

end Vive.Core.Check.CallTyping
