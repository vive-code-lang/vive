"""Synthetic dependency-query scheduling and cache experiment, not a language checker."""
import concurrent.futures
import hashlib
import json
import os
import resource
import time


def body_query(name, iterations):
    value = name.encode()
    for _ in range(iterations):
        value = hashlib.sha256(value).digest()
    return dict(symbol=name, digest=value.hex(), diagnostics=[])


def graph(count=96):
    return {f'm{i:03}': ([f'm{i-8:03}'] if i >= 8 else []) for i in range(count)}


def measure(dependencies, workers, cache, revision='clean'):
    started = time.perf_counter()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu_before = usage.ru_utime + usage.ru_stime
    pending, complete, running = set(dependencies), {}, {}
    hits = misses = 0
    interface_hashes = {}
    for name in sorted(dependencies):
        interface = 'i64->i64-v2' if revision == 'public' and name == 'm000' else 'i64->i64-v1'
        interface_hashes[name] = hashlib.sha256((interface + ''.join(interface_hashes[d] for d in dependencies[name])).encode()).hexdigest()
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
        while pending or running:
            ready = [name for name in sorted(pending) if all(d in complete for d in dependencies[name])]
            for name in ready:
                body = name + ('-edited' if revision == 'private' and name == 'm000' else '')
                key = hashlib.sha256(json.dumps([body, interface_hashes[name], 'synthetic-v1']).encode()).hexdigest()
                pending.remove(name)
                if key in cache:
                    complete[name] = cache[key]; hits += 1
                else:
                    running[pool.submit(body_query, name, 9000)] = (name, key); misses += 1
            if running:
                done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
                for future in done:
                    name, key = running.pop(future)
                    cache[key] = future.result(); complete[name] = cache[key]
            elif pending and not ready:
                raise ValueError('Dependency cycle; explicit interface SCC handling not implemented')
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    canonical = json.dumps([complete[n] for n in sorted(complete)], sort_keys=True)
    return dict(workers=workers, revision=revision, wall_seconds=time.perf_counter() - started,
                child_cpu_seconds=usage.ru_utime + usage.ru_stime - cpu_before,
                maximum_child_rss_kib=usage.ru_maxrss, cache_hits=hits, checked_queries=misses,
                canonical_result_hash=hashlib.sha256(canonical.encode()).hexdigest())


def run():
    results = []
    for workers in [n for n in (1, 2, 4) if n <= (os.cpu_count() or 1)]:
        for repeat in range(3):
            cache = {}
            for revision in ('clean', 'warm', 'private', 'public'):
                result = measure(graph(), workers, cache, revision)
                result['repeat'] = repeat; results.append(result)
    clean_hashes = {r['canonical_result_hash'] for r in results if r['revision'] == 'clean'}
    assert len(clean_hashes) == 1
    for result in results:
        if result['revision'] == 'warm': assert result['checked_queries'] == 0
        if result['revision'] == 'private': assert result['checked_queries'] == 1
        if result['revision'] == 'public': assert result['checked_queries'] == 12
    return dict(scope='96-node synthetic dependency/cache model, 9000 hash iterations per body; not compiler type-check scaling',
                runs=results, limitations=['No real language type/effect inference', 'Maximum child RSS is not aggregate concurrent memory',
                                          'Only a wide eight-chain graph is executed; other graph protocols remain unrun'])
