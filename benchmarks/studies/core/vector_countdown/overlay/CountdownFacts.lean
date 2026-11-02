import Vive.Values.RangeFacts

namespace Vive.Values.Countdown

structure State where
  length : Nat
  index : Nat
  limit : Nat

structure Facts where
  cap0 : Bool := false
  cap1 : Bool := false
  limitPositive : Bool := false
  indexLE : Bool := false
  indexLT : Bool := false
  indexPositive : Bool := false
  deriving DecidableEq, Inhabited

def Valid (f : Facts) (s : State) :=
  (f.cap0 = true → s.limit ≤ s.length) ∧
  (f.cap1 = true → s.limit ≤ s.length+1) ∧
  (f.limitPositive = true → 0 < s.limit) ∧
  (f.indexLE = true → s.index ≤ s.length) ∧
  (f.indexLT = true → s.index < s.length) ∧
  (f.indexPositive = true → 0 < s.index)

def join (a b : Facts) : Facts :=
  ⟨a.cap0 && b.cap0,a.cap1 && b.cap1,a.limitPositive && b.limitPositive,
   a.indexLE && b.indexLE,a.indexLT && b.indexLT,a.indexPositive && b.indexPositive⟩

theorem join_right (valid : Valid b s) : Valid (join a b) s :=
  ⟨fun h => valid.1 (Bool.and_eq_true_iff.mp h).2,
   fun h => valid.2.1 (Bool.and_eq_true_iff.mp h).2,
   fun h => valid.2.2.1 (Bool.and_eq_true_iff.mp h).2,
   fun h => valid.2.2.2.1 (Bool.and_eq_true_iff.mp h).2,
   fun h => valid.2.2.2.2.1 (Bool.and_eq_true_iff.mp h).2,
   fun h => valid.2.2.2.2.2 (Bool.and_eq_true_iff.mp h).2⟩

inductive Event where
  | keep | forget | measure | taken | fromLimit | decrement | positiveIndex | positiveLimit

/-- Arithmetic events carry a conditional bound proved from the actual
    UInt64 subtraction. Without positivity, wraparound remains unrestricted. -/
def Event.permits : Event → State → State → Prop
  | .keep,s,t => t = s
  | .forget,_,_ => True
  | .measure,s,t => t.length = s.length ∧ t.index = s.index ∧ t.limit ≤ t.length
  | .taken,s,t => t.length+1 = s.length ∧ t.index = s.index ∧ t.limit = s.limit
  | .fromLimit,s,t => t.length = s.length ∧ t.limit = s.limit ∧
      (0 < s.limit → t.index ≤ s.limit-1)
  | .decrement,s,t => t.length = s.length ∧ t.limit = s.limit ∧
      (0 < s.index → t.index ≤ s.index-1)
  | .positiveIndex,s,t => t = s ∧ 0 < s.index
  | .positiveLimit,s,t => t = s ∧ 0 < s.limit

def Event.apply (e : Event) (f : Facts) : Facts := match e with
  | .keep => f
  | .forget => {}
  | .measure => {f with cap0 := true,cap1 := true,limitPositive := false}
  | .taken => {f with cap0 := false,cap1 := f.cap0,indexLE := false,indexLT := false}
  | .fromLimit => {f with
      indexLE := (f.cap0 || f.cap1) && f.limitPositive
      indexLT := f.cap0 && f.limitPositive
      indexPositive := false}
  | .decrement => {f with
      indexLE := (f.indexLE || f.indexLT) && f.indexPositive
      indexLT := (f.indexLE || f.indexLT) && f.indexPositive
      indexPositive := false}
  | .positiveIndex => {f with indexPositive := true}
  | .positiveLimit => {f with limitPositive := true}

theorem Event.apply_sound {e : Event} (good : Valid f s) (step : e.permits s t) : Valid (e.apply f) t := by
  obtain ⟨cap0,cap1,lp,le,lt,ip⟩ := good
  cases e with
  | keep => exact step ▸ ⟨cap0,cap1,lp,le,lt,ip⟩
  | forget => simp [Event.apply,Valid]
  | measure =>
    obtain ⟨len,idx,bound⟩ := step
    refine ⟨fun _ => bound,fun _ => by omega,by simp [Event.apply],?_,?_,?_⟩
    · intro h; have := le h; change t.index ≤ t.length; omega
    · intro h; have := lt h; change t.index < t.length; omega
    · intro h; have := ip h; change 0 < t.index; omega
  | taken =>
    obtain ⟨len,idx,lim⟩ := step
    refine ⟨by simp [Event.apply],?_,?_,by simp [Event.apply],by simp [Event.apply],?_⟩
    · intro h; have := cap0 h; change t.limit ≤ t.length+1; omega
    · intro h; have := lp h; change 0 < t.limit; omega
    · intro h; have := ip h; change 0 < t.index; omega
  | fromLimit =>
    obtain ⟨len,lim,pred⟩ := step
    refine ⟨?_,?_,?_,?_,?_,by simp [Event.apply]⟩
    · intro h; have := cap0 h; change t.limit ≤ t.length; omega
    · intro h; have := cap1 h; change t.limit ≤ t.length+1; omega
    · intro h; have := lp h; change 0 < t.limit; omega
    · intro h
      obtain ⟨cap,pos⟩ := Bool.and_eq_true_iff.mp h
      have positive := lp pos
      have less := pred positive
      change t.index ≤ t.length
      rcases Bool.or_eq_true_iff.mp cap with h | h
      · have := cap0 h; omega
      · have := cap1 h; omega
    · intro h
      obtain ⟨cap,pos⟩ := Bool.and_eq_true_iff.mp h
      have positive := lp pos
      have less := pred positive
      have := cap0 cap
      change t.index < t.length
      omega
  | decrement =>
    obtain ⟨len,lim,pred⟩ := step
    have below : ((f.indexLE || f.indexLT) && f.indexPositive) = true → t.index < t.length := by
      intro h
      obtain ⟨bounded,pos⟩ := Bool.and_eq_true_iff.mp h
      have positive := ip pos
      have less := pred positive
      rcases Bool.or_eq_true_iff.mp bounded with h | h
      · have := le h; omega
      · have := lt h; omega
    refine ⟨?_,?_,?_,fun h => Nat.le_of_lt (below h),below,by simp [Event.apply]⟩
    · intro h; have := cap0 h; change t.limit ≤ t.length; omega
    · intro h; have := cap1 h; change t.limit ≤ t.length+1; omega
    · intro h; have := lp h; change 0 < t.limit; omega
  | positiveIndex =>
    rw [step.1]
    exact ⟨cap0,cap1,lp,le,lt,fun _ => step.2⟩
  | positiveLimit =>
    rw [step.1]
    exact ⟨cap0,cap1,fun _ => step.2,le,lt,ip⟩

end Vive.Values.Countdown
