import Vive.Values.IR

namespace Vive.Values.Declarations

/-- The shared access rule gives exactly the previous pack/unpack decision
    for any checked module and nominal declaration. -/
theorem localOpen (r : Record) (origin : String) :
    r.canOpenFrom (some origin) =
      (!r.isHostOwned && !((r.isPrivate || r.isResource) && r.origin != origin)) := by
  by_cases h : r.origin = origin
  · simp [Record.canOpenFrom, h]
  · have different : (r.origin != origin) = true := bne_iff_ne.mpr h
    have reversed : (origin == r.origin) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [Record.canOpenFrom, reversed, different]

/-- The shared rule also preserves the old ref.field access decision, including
    a private field explicitly marked readable in a different module. -/
theorem localRead (r : Record) (origin field : String) :
    r.canReadFieldFrom (some origin) field =
      (!r.isHostOwned && !((r.isPrivate || r.isResource) && r.origin != origin &&
        !r.readableFields.contains field)) := by
  rw [Record.canReadFieldFrom, localOpen]
  cases r.isHostOwned <;> cases r.isPrivate || r.isResource <;>
    cases r.origin != origin <;> cases r.readableFields.contains field <;> rfl

end Vive.Values.Declarations
