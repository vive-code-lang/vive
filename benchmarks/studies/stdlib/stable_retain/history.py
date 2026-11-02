"""Retained stable-sort and ordered-retain operation clocks."""
from benchmarks.studies.stdlib.paired_clock import validate
from .prepare import read

FAMILIES = tuple(read("originals"))


def grade(family):
    return validate(family, read("originals")[family])
