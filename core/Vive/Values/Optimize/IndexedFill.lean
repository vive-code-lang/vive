import Vive.Values.IR

/-! A checked pre-test loop that fills a byte interval with one invariant value. -/
namespace Vive.Values.IndexedFill

inductive Guard where
  | below
  | untilEqual

def Guard.instr (g : Guard) (i : Nat) (bound : Arg) (store finish : Nat) : Instr :=
  match g with
  | .below => .step (.cmp .lt (.reg i) bound) store finish
  | .untilEqual => .step (.cmp .eq (.reg i) bound) finish store

structure Loop (p : CheckedProc) (head : Nat) where
  guard : Guard
  index : Nat
  view : Nat
  bound : Arg
  value : Arg
  finish : Nat
  distinct : view ≠ index
  stable : bound ≠ .reg index ∧ value ≠ .reg index
  steps : ∃ store inc back storeNo incNo,
    p.code[head]? = some (guard.instr index bound store finish) ∧
    p.code[store]? = some (.step (.byteStore view (.reg index) value .u8) inc storeNo) ∧
    p.code[inc]? = some (.step (.bin .add index (.reg index) (.lit 1)) back incNo) ∧
    p.code[back]? = some (.jump head)

private def body? (p : CheckedProc) (head store finish i : Nat) (bound : Arg) (g : Guard)
    (test : p.code[head]? = some (g.instr i bound store finish)) : Option (Loop p head) := do
  match write : p.code[store]? with
  | some (.step (.byteStore view atIndex value .u8) inc storeNo) =>
    match bump : p.code[inc]? with
    | some (.step (.bin .add dst a one) back incNo) =>
      match jump : p.code[back]? with
      | some (.jump target) =>
        if shape : atIndex = .reg i ∧ dst = i ∧ a = .reg i ∧ one = .lit 1 ∧ target = head then
          if independent : view ≠ i ∧ bound ≠ .reg i ∧ value ≠ .reg i then
            return ⟨g,i,view,bound,value,finish,independent.1,independent.2,by
              rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩
              exact ⟨store,inc,back,storeNo,incNo,test,write,bump,jump⟩⟩
          else none
        else none
      | _ => none
    | _ => none
  | _ => none

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) :=
  match test : p.code[head]? with
  | some (.step (.cmp .lt (.reg i) bound) store finish) =>
    body? p head store finish i bound .below test
  | some (.step (.cmp .eq (.reg i) bound) finish store) =>
    body? p head store finish i bound .untilEqual test
  | _ => none

end Vive.Values.IndexedFill
