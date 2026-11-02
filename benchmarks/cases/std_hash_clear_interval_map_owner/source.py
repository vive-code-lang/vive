from benchmarks.cases.std_hash_common.sources import materialize


def write_source(root, directory):
    return materialize(root, directory, "clear-region", "map_owner")
