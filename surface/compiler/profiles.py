"""Source admission is separate from provider binding and host permission."""
from enum import Enum


class SourceProfile(Enum):
    CONTROL = 'control'
    READONLY_BYTES = 'readonly-bytes'


# Raw Checked/Parser controls keep their explicit defaults. Normal tools share
# this selection; provider bindings and host authority remain independent gates.
DEFAULT_SOURCE_PROFILE = SourceProfile.READONLY_BYTES
