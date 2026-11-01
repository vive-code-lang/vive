"""Source admission is separate from provider binding and host permission."""
from enum import Enum


class SourceProfile(Enum):
    CONTROL = 'control'
    READONLY_BYTES = 'readonly-bytes'


# The candidate must qualify before normal tools select it. Raw Checked/Parser
# controls keep their own explicit defaults even after that public selection.
DEFAULT_SOURCE_PROFILE = SourceProfile.CONTROL
