-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Classes.Ord
import Vive.JsonInput.Tree

/-! Tag selection for package variants. Recursive readers descend
    through smaller fields of type, layout and instruction trees. -/
namespace Vive.Compiler.Package.TreeCodec
open Lean

/-- A generated record codec supplies one list per field. -/
@[inline] private def joinFields : List (List α) → List α
  | [a] :: [b] :: rest => a :: b :: rest.flatten
  | rows => rows.flatten

@[scoped csimp] private theorem joinFields_eq : @List.flatten = @joinFields := by
  funext α rows
  unfold joinFields
  split <;> rfl

@[noinline] private def singleton (key : String) (value : Json) : Json :=
  .obj (.node .red .leaf key value .leaf)

@[noinline] private def entries (order : Ordering) (a : String) (x : Json) (b : String) (y : Json)
    (rest : List (String × Json)) : Json :=
  let tree : RBNode String (fun _ => Json) := match order with
    | .lt => .node .black (.node .red .leaf b y .leaf) a x .leaf
    | .eq => .node .black .leaf b y .leaf
    | .gt => .node .black .leaf a x (.node .red .leaf b y .leaf)
  .obj (rest.foldl (fun t (k,v) => t.insert compare k v) tree)

/-- Known field names let derived writers compute the order once
    and build the first two nodes without a temporary list. -/
@[inline] private def writeObject : List (String × Json) → Json
  | [] => .obj .leaf
  | [(key,value)] => singleton key value
  | (a,x) :: (b,y) :: rest => entries (compare b a) a x b y rest

@[scoped csimp] private theorem writeObject_eq : Json.mkObj = writeObject := by
  funext fields
  unfold writeObject
  split <;> try rfl
  rename_i a x b y rest
  cases h : compare b a <;>
    simp [entries,Json.mkObj,RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.setBlack,h] <;> rfl

def object (name : String) (fields : List (String × Json)) := singleton name (Json.mkObj fields)

export Vive.JsonInput (Part)

@[inline] private def singleTag? : (j : Json) → Option (String × Part j)
  | .obj (.node _ .leaf tag child .leaf) => some (tag,⟨child,by simp; omega⟩)
  | _ => none

/-- A single-tag object selects its constructor directly. For multiple
    tags replay the constructor priority of the derived archive reader. -/
structure Reader (α : Type) where
  alternatives : List String
  literal : String → Option α
  payload : {j : Json} → (Part j → Option α) → String → Part j → Option α

private def layer (r : Reader α) (j : Json) (read : Part j → Option α) : Option α :=
  if let some (tag,child) := singleTag? j then r.payload read tag child else
  match j with
  | .str key => r.literal key
  | .obj tree => r.alternatives.findSome? fun tag =>
    (JsonInput.member (.obj tree) tag).bind (r.payload read tag)
  | _ => none

@[specialize] def Reader.decode (r : Reader α) (j : Json) : Option α := layer r j fun child => r.decode child.val
termination_by sizeOf j
decreasing_by exact child.property

def Reader.read (r : Reader α) (j : Json) : Except String α :=
  match r.decode j with
  | some t => .ok t
  | none => .error "no inductive constructor matched"

/-- Derived readers decode an absent field as null. Return that value
    from the search itself, without wrapping each hit in an Option. -/
private def fieldOrNull (key : String) : RBNode String (fun _ => Json) → Json
  | .leaf => .null
  | .node _ left name v right =>
    if key == name then v else if key < name then fieldOrNull key left else fieldOrNull key right

@[noinline, nospecialize] private def readField (j : Json) (α : Type u) [FromJson α] (key : String) :=
  fromJson? (α := α) (if let .obj tree := j then fieldOrNull key tree else .null)

@[scoped csimp] private theorem readField_eq : @Json.getObjValAs? = @readField := by
  funext j α inst key
  cases j <;> try rfl
  rename_i tree
  simp only [readField,Json.getObjValAs?,Json.getObjValD,Json.getObjVal?]
  induction tree with
  | leaf => rfl
  | node c l k v r left right =>
    simp only [fieldOrNull,RBNode.find]
    by_cases same : key = k
    · subst k; simp; rfl
    · by_cases less : key < k <;> simp [compare, compareOfLessAndEq, same, less] <;> assumption

/-- Derived readers try constructors in order. Inlining the choice avoids
    allocating a continuation and lets the compiler discard unused errors. -/
@[inline] private def orNext (x : Except ε α) (next : Unit → Except ε α) :=
  inline (x.orElseLazy next)

@[scoped csimp] private theorem orNext_eq : @Except.orElseLazy = @orNext := rfl

@[noinline] private def wrongTag (j : Json) (tag : String) :=
  (singleTag? j).any (·.1 != tag)

private theorem missing (h : wrongTag j tag = true) :
    j.getObjVal? tag = .error s!"property not found: {tag}" := by
  unfold wrongTag singleTag? at h
  split at h
  · rename_i color key value
    have ne : key ≠ tag := bne_iff_ne.mp h
    simp only [Json.getObjVal?, RBNode.find]
    cases cmp : compare tag key <;> try rfl
    exact (ne (Std.LawfulEqCmp.eq_of_compare cmp).symm).elim
  · contradiction

/-- Literals only compare a string. For payloads, share the single-tag
    test and leave field decoding and multi-tag priority to Lean. -/
@[inline] private def parseTag (j : Json) (tag : String) (n : Nat) (fields : Option (Array Name)) :=
  if n == 0 then inline (j.parseTagged tag 0 fields)
  else if wrongTag j tag then .error s!"property not found: {tag}"
  else j.parseTagged tag n fields

@[scoped csimp] private theorem parseTag_eq : Json.parseTagged = parseTag := by
  funext j tag n fields
  unfold parseTag
  split
  · rename_i zero
    rw [eq_of_beq zero]
    rfl
  · rename_i nonzero
    split
    · rw [Json.parseTagged,if_neg nonzero,missing ‹_›]
    · rfl

end Vive.Compiler.Package.TreeCodec
