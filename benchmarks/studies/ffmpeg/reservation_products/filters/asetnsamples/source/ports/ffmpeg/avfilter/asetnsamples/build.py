"""Build the registered FFmpeg audio sample-frame filter."""
from pathlib import Path

from avfilter.flow.provider import link_library

SOURCE = Path(__file__).with_name('asetnsamples.vive')
LOCAL = ('asetnsamples_activate',)


def library(out, native, cc, runtime):
    return link_library(out, native, cc, runtime, SOURCE, LOCAL, ('asetnsamples_tail', 'asetnsamples_activate'), frames=True)
