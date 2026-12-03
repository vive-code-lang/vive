import Vive.Core.IR

namespace Vive.Core.Declarations

/-- Host-owned records and borrowed interfaces are opaque. A private record
    or resource can be opened only in its declaring module. -/
theorem localOpen (r : Record) (origin : Option String) :
    r.canOpenFrom origin = true ↔
      r.isHostOwned = false ∧ r.vtable = [] ∧
        ((r.isPrivate = false ∧ r.isResource = false) ∨ origin = some r.origin) := by
  simp [Record.canOpenFrom, and_assoc]

/-- Reading a field requires permission to open the record or a grant for
    that field. Both paths exclude host-owned records. -/
theorem localRead (r : Record) (origin : Option String) (field : String) :
    r.canReadFieldFrom origin field = true ↔
      r.isHostOwned = false ∧
        ((r.vtable = [] ∧ ((r.isPrivate = false ∧ r.isResource = false) ∨ origin = some r.origin)) ∨
          field ∈ r.readableFields) := by
  simp [Record.canReadFieldFrom, localOpen, and_or_left]

end Vive.Core.Declarations
