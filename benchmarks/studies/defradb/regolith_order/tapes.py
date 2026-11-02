"""Decode the two independently captured Regolith comparison streams."""
from collections import Counter
import gzip
from pathlib import Path
import struct

from benchmarks.toolchain_sources import issuer_lock

HERE = Path(__file__).resolve().parent
NAMES = {"full": "split-keys", "borrowed": "constituents", "framed": "constituents"}


def payload(receiver):
    return gzip.decompress((HERE / "fixtures" / f"{NAMES[receiver]}.bin.gz").read_bytes())


def materialize(cache, receiver):
    destination = cache / "tapes" / f"{NAMES[receiver]}.bin"
    with issuer_lock(destination):
        if not destination.is_file():
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(payload(receiver))
    return destination


def ordering(left, right):
    return (left > right) - (left < right) + 1


def grade(receiver):
    data = payload(receiver)
    offset = count = tied_users = 0
    orders, sites, shapes = Counter(), Counter(), Counter()
    while offset < len(data):
        if receiver == "full":
            expected, left_len, user_len, trailer_len = struct.unpack_from("<BIII", data, offset)
            offset += 13
            left = data[offset:offset + left_len]
            offset += left_len
            user = data[offset:offset + user_len]
            offset += user_len
            trailer = data[offset:offset + trailer_len]
            offset += trailer_len
            if len(left) < 9:
                actual = ordering(left, user + trailer)
            else:
                actual = ordering(left[:-9], user)
                if actual == 1:
                    tied_users += 1
                    actual = ordering(left[-9:], trailer)
            shapes[(left_len, user_len, trailer_len)] += 1
        else:
            site, expected, left_len, right_len = struct.unpack_from("<BBII", data, offset)
            offset += 10
            left = data[offset:offset + left_len]
            offset += left_len
            right = data[offset:offset + right_len]
            offset += right_len
            actual = ordering(left, right)
            sites[site] += 1
        if actual != expected:
            raise ValueError(f"{NAMES[receiver]} comparison {count} returned {actual}, expected {expected}")
        orders[actual] += 1
        count += 1
    return {"rows": count, "bytes": len(data), "orders": dict(sorted(orders.items())),
            "sites": dict(sorted(sites.items())), "tied_user_keys": tied_users,
            "shapes": [{"left": sizes[0], "right_user": sizes[1], "right_trailer": sizes[2], "rows": n}
                       for sizes, n in sorted(shapes.items())]}
