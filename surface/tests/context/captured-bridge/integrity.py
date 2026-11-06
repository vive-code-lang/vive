"""Independent literal receiver for the basic single-root bridge descriptors."""
import base64
from copy import deepcopy
import json
from installation import blob, require


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True, allow_nan=False) ==
            json.dumps(expected, sort_keys=True, allow_nan=False), message)


def interface(retained):
    # Literal actual Q01 public interface, independent of the captured checker.
    owner = dict(kind='nominal', name='Reader', arguments=[])
    def procedure(name, mask):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            dict(name='resource', ty=owner, entry=mask[0], ok=mask[1], err=mask[2], loanFrom=None),
            dict(name='data', ty=dict(kind='word'), entry=False, ok=True, err=True, loanFrom=None)])
    rows = [procedure('open_reader', (False, True, False)),
            procedure('read_reader', (True, True, True)), procedure('close_reader', (True, False, False))]
    if retained: rows.append(procedure('refuse_close_reader', (True, False, True)))
    return dict(procedures=rows, nominals=[dict(name='Reader', params=[], resource=True,
        hostOwned=False, constructible=False, anchor=None, fields=[])])


def expected_dependencies(request, metadata, bundle, retained=False):
    source, provider = request['source'], request['provider']
    from pathlib import Path
    def file_row(path, **extra):
        raw = Path(path).read_bytes()
        return dict(canonical=path, bytes=len(raw), blob=blob(raw), **extra)
    encoded_interface = json.dumps(interface(retained), sort_keys=True, separators=(',', ':'),
                                   ensure_ascii=False, allow_nan=False).encode('utf-8')
    return dict(kind='internal-captured-bridge-dependencies/1', public_revision=False,
        capture=dict(installation=metadata['installation'], member_count=38,
            compiler_revision='80f26bfb8033e367f12ff4247b03d3bd09d3458b',
            source_bytes=sum(len(base64.b64decode(row['source_b64'], validate=True)) for row in bundle['members']),
            objects=sorted([[row['module'], row['blob']] for row in metadata['members']])),
        source=dict(requested=source, canonical_entry=source, files=[file_row(source, logical=source)]),
        provider=dict(requested=provider, canonical_entry=provider, files=[file_row(provider)],
            interface_blob=blob(encoded_interface), interface_bytes=len(encoded_interface)),
        query=dict(artifact_blob='720751b17e2af30bb204c480952f007eec9962aa', artifact_bytes=37839408,
            build_record_blob='94f750fb6cdd88930206e962e282fb6b2fd83474',
            historical_build='540c6c0c66f4e9baa93104aa3425f636ea90939b',
            historical_Core_tree='babafb062254710ec3592f853e8a8a4b1271777b', checked_queries=2,
            requested_artifact=request['artifact'], requested_build_record=request['build_record'],
            authority='captured profile literals; same sealed read-only FD for both queries'),
        selection=request['selection'], source_profile='readonly-bytes',
        source_graph_limits=dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536),
        limits={**dict(max_bindings=32, max_walk_entries=8192, provider_files=128, provider_bytes=4194304,
            query_stdout=33554432, query_stderr=65536, query_seconds=120), **request.get('limits', {})},
        anchor=str(Path(source).parent),
        trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
              'historical build assertion is not source equivalence; no public basis or runtime/native theorem')


def verify_dependencies(actual, expected):
    same(actual, expected, 'complete independent dependency descriptor mismatch')


def corruption_controls(positives, oracle, states, verify_facts):
    """Change observed replies after collection; these are receiver fault controls."""
    detected = []
    def expect(label, check):
        try: check()
        except RuntimeError: detected.append(label)
        else: raise RuntimeError('independent receiver accepted corruption: ' + label)
    for name, alter in [
        ('A04', lambda facts: facts['live'].__setitem__(0, deepcopy(facts['name_resolution']['h']))),
        ('A09', lambda facts: facts.__setitem__('loop', None)),
        ('A11', lambda facts: facts['trap_duty'][0].__setitem__('action', 'close_reader')),
        ('A02', lambda facts: facts['site'].__setitem__('ordinal', facts['site']['ordinal'] + 1))]:
        facts = deepcopy(positives[name]['facts']); alter(facts)
        expect('facts-' + name, lambda: verify_facts(facts, states[name], oracle, positives[name]['source']))
    observed = positives['A02']; baseline = observed['dependencies']; expected = observed['expected_dependencies']
    for component in baseline:
        damaged = deepcopy(baseline); del damaged[component]
        expect('descriptor-remove-' + component, lambda: verify_dependencies(damaged, expected))
    # Every leaf, including unknown/unused metadata identity, must participate.
    def leaves(value, path=()):
        if type(value) is dict:
            for key, item in value.items(): yield from leaves(item, (*path, key))
        elif type(value) is list:
            for index, item in enumerate(value): yield from leaves(item, (*path, index))
        else: yield path, value
    for path, value in leaves(baseline):
        damaged = deepcopy(baseline); parent = damaged
        for part in path[:-1]: parent = parent[part]
        parent[path[-1]] = (not value) if type(value) is bool else value + 1 if type(value) is int else str(value) + '!'
        expect('descriptor-leaf-' + '.'.join(map(str, path)), lambda: verify_dependencies(damaged, expected))
    return detected
