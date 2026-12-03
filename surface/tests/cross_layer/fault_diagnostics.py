"""Exact Reference fault text at a validated source site."""
from enum import Enum


class FaultDiagnostic(str, Enum):
    AUTHORED = "authored-procedure"
    LEGACY_WORKER = "fault in procedure"
    LEGACY_VALUE_WORKER = "fault in value procedure"

    @classmethod
    def recorded(cls, report, *, original=LEGACY_WORKER):
        """The first receipts in each series predate the fault_diagnostic field."""
        return cls(report.get("fault_diagnostic", original))

    def message(self, site):
        if self is FaultDiagnostic.AUTHORED:
            return f"{site['location']}: fault in procedure '{site['source_procedure']}'"
        return f"{site['location']}: {self.value} '{site['procedure']}'"
