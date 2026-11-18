"""Pass FFmpeg's optional header-log callback to checked registered readers."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
TRACE_GRANT = ('--trust-foreign-module', HERE / 'observe.vive')
EVENT_HEADER = ('-include', HERE / 'event.h')


def install_observer(include):
    shutil.copyfile(HERE / 'observer.h', include / 'vive_mpa_header_observer.h')
