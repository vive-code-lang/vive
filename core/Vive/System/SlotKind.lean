namespace Vive.System

/-- Slot occupancy shared by source declarations and bank values. -/
inductive Kind where | vacant | word | owner
  deriving DecidableEq, Repr

end Vive.System
