# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Trial bindings for files whose original contexts did not admit."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tarfile


def candidates(base, selected):
    providers = []
    rejected = []
    admitted = set()
    with tarfile.open(base) as tar:
        revision = json.load(tar.extractfile('meta.json'))['compilerRevision']
        for row in map(json.loads, tar.extractfile('results.jsonl')):
            job = row['input']
            path = job['path']
            if job['kind'] == 'file':
                providers.append(path)
                if 'unavailable' in row and selected(path):
                    rejected.append(path)
            if 'local' in row and job['kind'] != 'forwarding':
                admitted.add(path)
    return revision, providers, [c for c in rejected if c not in admitted]


def discover(base, source, prepared, exe, selected, compiler):
    """Query every candidate pair, then return the admitted pairs for proof checking."""
    previous, providers, pending = candidates(base, selected)
    data = prepared / 'discovery'
    data.mkdir()

    def write(key, value):
        file = data / f'{key}.json'
        file.write_text(json.dumps(value, indent=2) + '\n')
        return file

    def call(clients, options):
        rows = subprocess.check_output([exe, clients, *options], cwd=source, text=True)
        return rows.replace(str(source.parent), '$CENSUS').removesuffix('\n').split('\n') if rows else []

    checked = call(write('pending', pending), ['preflight'])
    capture = dict(zip(pending, map(json.loads, checked), strict=True))
    write('captures', capture)
    clients = [path for path, response in capture.items() if isinstance(response, list)]
    client_file = write('clients', clients)

    def survey(paths):
        return zip(paths, call(client_file, paths), strict=True)

    # Each batch loads the client graphs once. Spread large providers
    # across batches, then preserve that order in the result rows.
    providers.sort(key=lambda p: (source / p).stat().st_size, reverse=True)
    width = os.cpu_count() or 1
    batches = [providers[i::width] for i in range(min(width, len(providers)))]
    jobs = []
    linked = set()
    available = 0
    with ThreadPoolExecutor() as pool, (data / 'admission.jsonl').open('w') as f:
        for batch in pool.map(survey, batches):
            for provider, row in batch:
                results = json.loads(row)
                f.write(json.dumps(dict(provider=provider, results=results), separators=(',', ':')) + '\n')
                if isinstance(results, str):
                    continue
                available += 1
                for path, roots in zip(clients, results, strict=True):
                    if isinstance(roots, list):
                        jobs.append(dict(kind='trial', path=path, provider=provider))
                        linked.add(path)
    write('summary', dict(originalCompiler=previous, discoveryCompiler=compiler,
                          pending=len(pending), captured=len(clients), providers=len(providers),
                          admittedProviders=available, attemptedBindings=available * len(clients),
                          clientsWithBinding=len(linked), admittedPairs=len(jobs)))
    return sorted(jobs, key=lambda j: (j['path'], j['provider']))

def imports(previous, source):
    """Query each loaded client module directly with its original provider."""
    with tarfile.open(previous) as t:
        queried = {(j['path'], j.get('provider')) for j in json.load(t.extractfile('cohort.json'))}
        for row in map(json.loads, t.extractfile('results.jsonl')):
            job = row['input']
            provider = job.get('provider')
            for label, physical in row.get('supplied', {}).get('client', {}).items():
                if job['kind'] == 'staged':
                    path = job['copies'].get(label)
                    if path is None:
                        continue
                elif job['kind'] in ('vendored', 'forwarding'):
                    base = f"$CENSUS/{job['kind']}/{provider}/{job['path']}/"
                    name = physical.removeprefix(base)
                    path = job['copies'].get(name, str(Path(job['path']).parent / name))
                else:
                    path = physical.removeprefix('$CENSUS/source/')
                pair = (path, provider)
                if pair not in queried and (source / path).is_file():
                    queried.add(pair)
                    yield dict(kind='dependency', path=path, provider=provider,
                               evidence=dict(client=job['path'], label=label))
