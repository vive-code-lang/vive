"""Exercise dependency order and refusal on a two-version unsigned LWW field."""

from pathlib import Path
import sys

from history import History, buffer


def field(priority, parent=None):
    # {"delta": {"lww": {"data": h'01', "priority": N, "fieldName": "x",
    # "collectionVersionID": "v"}}} with an optional one-element heads array.
    delta = (b"\x65delta\xa1\x63lww\xa4\x64data\x41\x01\x68priority"
             + bytes([priority]) + b"\x69fieldName\x61x\x73collectionVersionID\x61v")
    if parent is None:
        return b"\xa1" + delta
    return b"\xa2" + delta + b"\x65heads\x81\xd8\x2a\x58\x25\x00" + parent


def main(library):
    history = History(library)
    first = field(1)
    parent = history.identify(buffer(first))
    second = field(2, parent)
    tip = history.identify(buffer(second))
    assert history.plan(tip, [second, first, first], 2, 3) == (None, tip, [parent, tip])
    assert history.plan(tip, [second], 2, 3) == ("missing", parent, [])
    assert history.plan(tip, [second, first], 1, 3) == ("depth", parent, [])
    assert history.plan(tip, [second, first], 2, 2) == ("fuel", parent, [])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
