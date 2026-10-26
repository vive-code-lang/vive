import Vive.Optimize.CursorOrder

namespace Vive.Optimize.Cursor

/-- Compile a relation into either a constant or a function of the incoming
    fact table. Slot selection and hash lookups happen when building a query. -/
inductive Query (α : Type) where
  | const (v : α)
  | read (f : Facts → α)

def Query.run (s : Facts) : Query α → α
  | .const v => v
  | .read f => f s

def Query.map (f : α → β) : Query α → Query β
  | .const a => .const (f a)
  | .read g => .read fun s => f (g s)

@[simp] theorem Query.run_map {q : Query α} : (q.map f).run s = f (q.run s) := by cases q <;> rfl

def Query.and : Query Bool → Query Bool → Query Bool
  | .const v, b => if v then b else .const false
  | a, .const v => if v then a else .const false
  | .read a, .read b => .read fun s => a s && b s

@[simp] theorem Query.run_and {a b : Query Bool} : (a.and b).run s = (a.run s && b.run s) := by
  cases a with
  | const v => cases v <;> simp [and,run]
  | read => cases b with | const v => cases v <;> simp [and,run] | read => rfl

def Query.or : Query Bool → Query Bool → Query Bool
  | .const v, b => if v then .const true else b
  | a, .const v => if v then .const true else a
  | .read a, .read b => .read fun s => a s || b s

@[simp] theorem Query.run_or {a b : Query Bool} : (a.or b).run s = (a.run s || b.run s) := by
  cases a with
  | const v => cases v <;> simp [or,run]
  | read => cases b with | const v => cases v <;> simp [or,run] | read => rfl

def Query.any (xs : List α) (p : α → Query Bool) : Query Bool :=
  xs.foldr (fun x tail => (p x).or tail) (.const false)

@[simp] theorem Query.run_any {xs : List α} :
    (Query.any xs p).run s = xs.any (fun x => (p x).run s) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    change ((p a).or (any tail p)).run s = ((p a).run s || tail.any fun x => (p x).run s)
    rw [run_or, ih]

def Query.best : Query Order → Query Order → Query Order
  | .const .strict, _ | _, .const .strict => .const .strict
  | .const .unknown, b => b
  | a, .const .unknown => a
  | .const .weak, b => b.map (Order.weak.best ·)
  | a, .const .weak => a.map (·.best .weak)
  | .read a, .read b => .read fun s =>
      let v := a s
      if v == .strict then .strict else v.best (b s)

@[simp] theorem Query.run_best {a b : Query Order} : (a.best b).run s = (a.run s).best (b.run s) := by
  cases a with
  | const u => cases u <;> cases b with
    | const v => cases v <;> rfl
    | read g => cases h : g s <;> simp [best,run,map,Order.best,h]
  | read f => cases b with
    | const v => cases v <;> cases h : f s <;> simp [best,run,map,Order.best,h]
    | read g => cases h : f s <;> simp [best,run,Order.best,h]

def Domain.reader (d : Domain) (a b : Term) : Query Order :=
  let k := (a,b)
  let i := d.positions[k]?.getD d.keys.size
  let implicit := intrinsic a b
  if d.keys[i]? = some k then
    if implicit == .strict then .const .strict else .read fun s => implicit.best (s[i]?.getD .unknown)
  else .const implicit

@[simp] theorem Domain.run_reader {d : Domain} : (d.reader a b).run s = d.read s a b := by
  unfold reader Domain.read
  dsimp only
  split
  · split
    · rename_i strongest
      rw [beq_iff_eq.mp strongest]
      cases s[d.positions[(a,b)]?.getD d.keys.size]?.getD .unknown <;> rfl
    · rfl
  · cases intrinsic a b <;> rfl

abbrev Rule := Term → Term → Query Order
abbrev Sound (rule : Rule) (s : Facts) (x : System.State) :=
  ∀ a b, ((rule a b).run s).holds (a.val x) (b.val x)

theorem Domain.reader_sound (valid : Valid d facts x) : Sound d.reader facts x := by
  intro a b
  rw [Domain.run_reader]
  exact d.read_sound valid a b

abbrev Kernel := Array (Query Order)

def Domain.compile (d : Domain) (rule : Rule) : Kernel := d.keys.map fun (a,b) => rule a b
def Kernel.eval (k : Kernel) (f : Facts) : Facts := k.map (·.run f)

theorem Domain.compile_sound (h : Sound rule facts x) : Valid d ((d.compile rule).eval facts) x := by
  intro i a b o hk cell
  simp [Kernel.eval, Domain.compile, Array.getElem?_map, hk] at cell
  exact cell ▸ h a b

end Vive.Optimize.Cursor
