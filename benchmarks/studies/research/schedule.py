"""Retain the original eight-chain dependency and incremental-cache experiment."""

import sys

from parallel import graph, measure


def run(out, args):
    dependencies = graph(24)
    results, clean_results = [], set()
    for worker_count in (1, 2):
        cache = {}
        for revision, expected in (("clean", 24), ("warm", 0), ("private", 1), ("public", 3)):
            row = measure(dependencies, worker_count, cache, revision)
            if row["checked_queries"] != expected or row["cache_hits"] != len(dependencies) - expected:
                raise ValueError(f"wrong cache invalidation for {revision}")
            result = row.pop("canonical_result_hash")
            if revision == "clean":
                clean_results.add(result)
            if sys.platform == "darwin":
                row["maximum_child_rss_kib"] //= 1024
            results.append(row)
    if len(clean_results) != 1:
        raise ValueError("changing worker count changed clean query results")
    return dict(nodes=len(dependencies), chains=8, hash_iterations_per_body=9000, runs=results)
