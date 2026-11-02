from benchmarks.cases.stdlib.hash.std_hash_common.sources import materialize


def write_source(root, directory):
    return materialize(root, directory, "hash-storage", "map_owner")
