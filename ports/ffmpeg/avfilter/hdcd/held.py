"""Compare sample output and ownership of retained native HDCD input frames."""
from pathlib import Path

from avfilter.linked_tests import compare_linked_output


def check(stock, candidate):
    compare_linked_output(stock, candidate, Path(__file__).with_name("held.c"), 4 * 3 * 2 * 511 * 4)
    print("hdcd: 24 held-frame outputs match across four rounding modes")
