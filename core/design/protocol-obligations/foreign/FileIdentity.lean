import Std

/-! A library law for file adapters. An identity denotes an open object while
its handle is held. Names may be rebound between any two host operations. -/
namespace FileIdentity

variable {Name Id Bytes : Type} [DecidableEq Name]

def bind (names : Name → Option Id) (path : Name) (to : Option Id) : Name → Option Id :=
  fun n => if n = path then to else names n

def checkPath (policy : Id → Id → Bool) (names : Name → Option Id) (path : Name) (dst : Id) : Bool :=
  (names path).any (fun current => policy current dst)

/-- A file was acquired at `path`, then a rename occurred. The admission code
only sees the new lookup and the actual destination. -/
def PathSound (path : Name) (policy : Id → Id → Bool) : Prop :=
  ∀ names held replacement dst, names path = some held →
    checkPath policy (bind names path (some replacement)) path dst = true → held ≠ dst

/-- With unconstrained renames, any sound policy using only the later lookup
must refuse every pair, including writes to a genuinely distinct file. -/
theorem path_sound_iff_deny_all (path : Name) (policy : Id → Id → Bool) :
    PathSound path policy ↔ ∀ now dst, policy now dst = false := by
  constructor
  · intro safe now dst
    cases h : policy now dst with
    | false => rfl
    | true =>
      exact (safe (fun _ => some dst) dst now dst rfl (by simp [checkPath, bind, h]) rfl).elim
  · intro deny names held replacement dst _ admit
    simp [checkPath, bind, deny] at admit

/-- An adapter can save a compact token instead of the full identity. To accept
exactly the distinct outputs, that token must distinguish the identities that
can occur in the model. No representation or size is prescribed. -/
theorem exact_token_iff_injective {Token : Type} [DecidableEq Id] [DecidableEq Token] (mark : Id → Token) :
    (∃ policy : Token → Id → Bool, ∀ src dst, policy (mark src) dst = true ↔ src ≠ dst) ↔
      (∀ {a b}, mark a = mark b → a = b) := by
  constructor
  · rintro ⟨policy, answers⟩ a b same
    if equal : a = b then exact equal else
    have granted := (answers a b).2 equal
    rw [same] at granted
    exact ((answers b b).1 granted rfl).elim
  · intro injective
    refine ⟨fun stamp dst => decide (stamp ≠ mark dst), ?_⟩
    intro src dst
    simp only [decide_eq_true_eq]
    exact ⟨fun apart h => apart (congrArg mark h), fun apart h => apart (injective h)⟩

/-- A separate name-based unlink removes a concurrent replacement, even if
the previously checked directory entry named the adapter's own object. -/
theorem separate_unlink_removes_replacement {names : Name → Option Id} {path : Name} {own other : Id}
    (checked : names path = some own) (different : other ≠ own) :
    let afterRename := bind names path (some other)
    names path ≠ afterRename path ∧ afterRename path = some other ∧ (bind afterRename path none) path = none := by
  simp [bind, checked, Ne.symm different]

variable [DecidableEq Id]

structure Writer (held : List Id) where
  object : Id
  distinct : object ∉ held

def admit (held : List Id) (dst : Id) : Option (Writer held) :=
  if h : dst ∈ held then none else some ⟨dst, h⟩

theorem admits_exactly_distinct (held : List Id) (dst : Id) :
    (admit held dst).isSome = true ↔ dst ∉ held := by
  by_cases h : dst ∈ held <;> simp [admit, h]

theorem admitted_object {held : List Id} {dst : Id} {w : Writer held}
    (ok : admit held dst = some w) : w.object = dst := by
  unfold admit at ok
  split at ok
  · cases ok
  · cases ok
    rfl

structure World (Name Id Bytes : Type) where
  names : Name → Option Id
  contents : Id → Bytes

inductive Action (Name Bytes : Type) (held : List Id) where
  | rename (path : Name) (to : Option Id)
  | write (output : Writer held) (bytes : Bytes)

def step {held : List Id} (w : World Name Id Bytes) : Action Name Bytes held → World Name Id Bytes
  | .rename n to => { w with names := bind w.names n to }
  | .write output bytes =>
    { w with contents := fun i => if i = output.object then bytes else w.contents i }

private theorem one_step (w : World Name Id Bytes) (a : Action Name Bytes held) (source : i ∈ held) :
    (step w a).contents i = w.contents i := by
  cases a with
  | rename => rfl
  | write output bytes =>
    have different : i ≠ output.object := fun eq => output.distinct (eq ▸ source)
    simp [step, different]

/-- Once admitted, any number of writes can reuse the same owned destination.
Arbitrary name changes can interleave with them. Every held input's contents
are preserved by this sequence of adapter operations. -/
theorem admitted_trace_preserves_input (w : World Name Id Bytes)
    (ops : List (Action Name Bytes held)) (source : i ∈ held) :
    (ops.foldl step w).contents i = w.contents i := by
  induction ops generalizing w with
  | nil => rfl
  | cons a rest ih => exact (ih (step w a)).trans (one_step w a source)

end FileIdentity
