"""Map resolved draft collection exports to their 1.0 names."""
from pathlib import Path


_NAMES = {
    "owned_map_storage.vive": {
        "map_insert": "map_insert_if_absent",
        "map_get_or_insert": "map_copy_or_insert",
        "map_capacity_ref": "map_capacity",
    },
    "owned_hash_set.vive": {
        "set_insert": "set_insert_if_absent",
        "set_capacity_ref": "set_capacity",
    },
    "hash_policy.vive": {"policy_set_insert": "policy_set_insert_if_absent"},
    "map.vive": {
        "insert": "insert_if_absent",
        "get": "copy",
        "get_bytes": "copy_bytes",
        "borrow_get": "get",
        "borrow_bytes": "get_bytes",
        "borrow_text": "get_text",
        "take_key": "remove",
        "take_bytes": "remove_bytes",
        "next": "scan_next",
        "Map": "HashMap",
        "Iter": "HashMapIter",
        "Drain": "HashMapDrain",
    },
}


def renamed(src, origin, name):
    """Look up an export in its defining SDK file before applying local aliases."""
    path = Path(origin)
    if path.parent == src.draft / "core/std":
        return _NAMES.get(path.name, {}).get(name, name)
    return name
