import Std

namespace Vive.Values.Compaction

/-- The index is a proposition about the length. Lean erases it from each
    node, so an unread element occupies the same two fields as a list cons. -/
inductive Spine (α : Type) : (Nat → Prop) → Type where
  | nil : Spine α (· = 0)
  | cons : α → Spine α p → Spine α (fun n => ∃ m, n = m + 1 ∧ p m)

/-- Only the cursor root stores a count. Its proof covers every constructed
    sequence, including a cursor nested inside a Reference value. -/
structure Unread (α : Type) where
  shape : Nat → Prop
  spine : Spine α shape
  size : Nat
  valid : shape size

namespace Unread

def empty : Unread α := ⟨_, .nil, 0, rfl⟩
instance : Inhabited (Unread α) := ⟨empty⟩

@[inline] def cons (x : α) : Unread α → Unread α
  | ⟨_, tail, n, h⟩ => ⟨_, .cons x tail, n+1, ⟨n, rfl, h⟩⟩

def ofList (xs : List α) : Unread α := xs.foldr cons empty

/-- The default foldr first copies the list into an Array. Reversing the
    list lets construction consume its cells directly. -/
private def ofListTR (xs : List α) : Unread α := xs.reverse.foldl (fun u x => cons x u) empty

@[csimp] private theorem ofList_eq_ofListTR : @ofList = @ofListTR := by
  funext α xs
  simp [ofList, ofListTR]

instance : Coe (List α) (Unread α) := ⟨ofList⟩

private def elements : Spine α p → List α
  | .nil => []
  | .cons x xs => x :: elements xs

private def reverseOnto (acc : List α) : Spine α p → List α
  | .nil => acc
  | .cons x xs => reverseOnto (x :: acc) xs

private theorem reverseOnto_eq (xs : Spine α p) (acc : List α) :
    reverseOnto acc xs = (elements xs).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [reverseOnto, elements, ih, List.append_assoc]

private def elementsTR (xs : Spine α p) := (reverseOnto [] xs).reverse

@[csimp] private theorem elements_eq_elementsTR : @elements = @elementsTR := by
  funext α p xs
  simp [elementsTR, reverseOnto_eq]

def toList (u : Unread α) := elements u.spine

private def appendElements (acc : Array α) : Spine α p → Array α
  | .nil => acc
  | .cons x xs => appendElements (acc.push x) xs

@[simp] def appendToArray (u : Unread α) (acc : Array α) := (acc.toList ++ u.toList).toArray

private def appendToArrayImpl (u : Unread α) (acc : Array α) := appendElements acc u.spine

@[csimp] private theorem appendToArray_eq_impl : @appendToArray = @appendToArrayImpl := by
  funext α u acc
  apply Array.toList_inj.mp
  obtain ⟨_,xs,n,valid⟩ := u
  change (acc.toList ++ elements xs).toArray.toList = (appendElements acc xs).toList
  clear valid n
  induction xs generalizing acc with
  | nil => simp [appendElements, elements]
  | cons x xs ih => simpa [appendElements, elements, List.append_assoc] using ih (acc.push x)

def toArray (u : Unread α) := u.appendToArray (Array.emptyWithCapacity u.size)

private theorem size_elements (xs : Spine α p) (h : p n) : n = (elements xs).length := by
  induction xs generalizing n with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨m,rfl,hm⟩ := h
    simp [elements, ih hm]

theorem size_toList (u : Unread α) : u.size = u.toList.length := size_elements u.spine u.valid

@[simp] theorem toList_ofList (xs : List α) : (ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

@[simp] theorem size_ofList (xs : List α) : (ofList xs).size = xs.length := by
  rw [size_toList, toList_ofList]

theorem ofList_toList (u : Unread α) : ofList u.toList = u := by
  obtain ⟨p,xs,n,h⟩ := u
  induction xs generalizing n with
  | nil => subst n; rfl
  | cons x xs ih =>
    obtain ⟨m,rfl,hm⟩ := h
    exact congrArg (cons x) (ih m hm)

def uncons : Unread α → Option (α × Unread α)
  | ⟨_, .nil, _, _⟩ => none
  | ⟨_, .cons x xs, n, h⟩ =>
    some (x, ⟨_, xs, n - 1, by obtain ⟨m,rfl,hm⟩ := h; simpa using hm⟩)

@[simp] theorem uncons_nil : (ofList ([] : List α)).uncons = none := rfl
@[simp] theorem uncons_cons (x : α) (xs : List α) :
    (ofList (x :: xs)).uncons = some (x, ofList xs) := rfl

/-- Traverse the existing spine without growing the C stack. The rebuilt
    prefix owns only the elements that still belong to the cursor. -/
def unsnoc (u : Unread α) : Option (α × Unread α) :=
  match reverseOnto [] u.spine with
  | [] => none
  | x :: rest => some (x, rest.foldl (fun tail y => cons y tail) empty)

@[simp] theorem unsnoc_nil : (ofList ([] : List α)).unsnoc = none := rfl

@[simp] theorem unsnoc_append (xs : List α) (x : α) :
    (ofList (xs ++ [x])).unsnoc = some (x, ofList xs) := by
  have reversed (u : Unread α) : reverseOnto [] u.spine = u.toList.reverse := by
    simp [reverseOnto_eq, toList]
  simp only [unsnoc, reversed, toList_ofList, List.reverse_append]
  simp [ofList]

end Unread
end Vive.Values.Compaction

