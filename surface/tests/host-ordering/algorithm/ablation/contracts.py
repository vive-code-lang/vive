"""Frozen ablation data; no compiler, tokenizer or runtime qualification.

Git reads select immutable authored inputs. Returned dictionaries are fresh;
filesystem checks establish bytes/kinds/placement, not tool authenticity or a
Source/Core/native execution result. Root owns those separate guarded actors.
"""
from copy import deepcopy
from functools import lru_cache
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess


ROOT = Path(__file__).resolve().parents[5]
BASE = 'surface/tests/host-ordering/algorithm/'
HERE = BASE + 'ablation/'
DESIGN = '0a355880db014a350e47f7049003d222ea753e61'
CANDIDATES = '5ac56474b3dd26e38d08c7a627e6b7e498656589'
MODULES = '1c79884aefd46ed56a398ca6203871d2bf3a28c7'
RUNTIME = '0bc7fcf5ae96c3d4a1d44e376cb7b2a1793d62a0'
ARM_IDS = ('A0', 'A1', 'A0M', 'A1M', 'A2', 'A3')
STRATA = {'legacy': ('A0', 'A1'), 'module': ('A0M', 'A1M', 'A2', 'A3')}
SOURCE = BASE + 'source.vive'
WRAPPERS = BASE + 'accessor-wrappers.vive'
PROVIDER = BASE + 'provider.vive'
HOST = 'core/bench/defradb-ordering/host.vive'
PLAN = BASE + 'plan.json'
OLD_PLAN = 'surface/tests/host-ordering/source-plan.json'
BEHAVIOR = 'surface/tests/host-ordering/behavior.json'
CONTROLLED = BASE + 'controlled-source-plan.json'
MATERIALIZATION = HERE + 'candidates/materialization.json'
MODULE_API = HERE + 'module-profile/api.json'
RUNTIME_PLAN = HERE + 'runtime-plan.json'
ARM_PATHS = {
    'A0': SOURCE,
    'A1': HERE + 'candidates/A1/source.vive',
    'A0M': HERE + 'module-profile/A0M/source.vive',
    'A1M': HERE + 'module-profile/A1M/source.vive',
    'A2': HERE + 'candidates/A2/source.vive',
    'A3': HERE + 'candidates/A3/source.vive',
}
FREEZES = {
    HERE + 'PLAN.md': DESIGN,
    HERE + 'manifest.json': DESIGN,
    MATERIALIZATION: CANDIDATES,
    MODULE_API: MODULES,
    HERE + 'module-profile/AMENDMENT.md': MODULES,
    RUNTIME_PLAN: RUNTIME,
    BASE + 'accessor-source-plan.json': '8151c063337ddf4ce80d449cad6d1de76431e447',
    BASE + 'evidence.py': 'dd7e4f7f293e1af0a38e4deb8a3849825da43fdf',
    SOURCE: '871d511da16cdbb4324d32387585447828d2b322',
    WRAPPERS: '2d069a776f8e3a7a5f79813207676d929a9eeb8e',
    PROVIDER: 'c642f77a8de9e3138e9112d0a645eae759f83959',
    HOST: '062c7bfb846537c8f4d7c13666584d65e45c7fb6',
    PLAN: '9910aa9791f86adaaf333be6a3b71f49dc1c7ea0',
    OLD_PLAN: '062c7bfb846537c8f4d7c13666584d65e45c7fb6',
    BEHAVIOR: '4dcb3af2d02ac2090bcb9884f1c1d957494a746a',
    CONTROLLED: 'd4a1f4cb11011ae44a72c6ca27b28fc623cf908f',
}
for _arm in ARM_IDS:
    if _arm not in ('A0',):
        FREEZES[ARM_PATHS[_arm]] = MODULES if _arm.endswith('M') else CANDIDATES
    if _arm.endswith('M'):
        FREEZES[str(PurePosixPath(ARM_PATHS[_arm]).parent / 'q.vive')] = MODULES
    if _arm in ('A2', 'A3'):
        FREEZES[str(PurePosixPath(ARM_PATHS[_arm]).parent / 'host_accessor_wrappers.vive')] = CANDIDATES


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _git(*args):
    process = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, timeout=30)
    require(process.returncode == 0 and not process.stderr, 'immutable Git read failed')
    return process.stdout


def _frozen(path, revision=None):
    require(path in FREEZES, 'unregistered ablation input')
    return _read_blob(path, revision or FREEZES[path])


@lru_cache(maxsize=64)
def _read_blob(path, revision):
    require(re.fullmatch('[0-9a-f]{40}', revision) is not None, 'mutable freeze revision')
    row = _git('ls-tree', revision, '--', path).decode('utf-8')
    match = re.fullmatch(r'100644 blob ([0-9a-f]{40})\t' + re.escape(path) + r'\n', row)
    require(match is not None, 'frozen input is not an exact regular 0644 Git blob')
    return match[1], _git('cat-file', 'blob', match[1]).decode('utf-8')


def frozen_text(path, revision=None):
    return _frozen(path, revision)[1]


def receipt_freezes(report):
    if report.get('native_backend') != 'c':
        return FREEZES
    return {**FREEZES, BASE + 'evidence.py': 'e8ebd2e06396e0e541523fa06781ed4c988f01a8'}


def _unique_json(text):
    def pairs(rows):
        result = {}
        for key, value in rows:
            require(key not in result, 'duplicate frozen JSON key')
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=pairs)


def load_contracts():
    """Fresh immutable-packet copies; no live compiler metadata is consulted."""
    for path in FREEZES:
        _frozen(path)
    packets = {name: _unique_json(frozen_text(path)) for name, path in (
        ('design', HERE + 'manifest.json'), ('materialization', MATERIALIZATION),
        ('module_profile', MODULE_API), ('algorithm', PLAN), ('source_plan', OLD_PLAN),
        ('behavior', BEHAVIOR), ('controlled', CONTROLLED), ('runtime_plan', RUNTIME_PLAN),
        ('wrappers', BASE + 'accessor-source-plan.json'))}
    require([row['id'] for row in packets['materialization']['candidates']] == ['A1', 'A2', 'A3'],
            'wrong frozen candidate set/order')
    require(packets['materialization']['design']['revision'] == DESIGN, 'wrong design origin')
    require(packets['design']['files']['L0']['revision'] == FREEZES[SOURCE] and
            packets['design']['files']['W']['revision'] == FREEZES[WRAPPERS] and
            packets['design']['files']['P']['revision'] == FREEZES[PROVIDER] and
            packets['design']['files']['H']['revision'] == FREEZES[HOST], 'wrong common source origin')
    require([row['id'] for row in packets['runtime_plan']['arms']] == list(ARM_IDS), 'wrong runtime arm order')
    for row in packets['runtime_plan']['freezes'].values():
        path = row['path'] if row.get('repository_relative') else BASE + row['path']
        require(path in FREEZES and FREEZES[path] == row['revision'], 'runtime plan references another freeze')
    for row in packets['runtime_plan']['arms']:
        source = packets['runtime_plan']['files'][row['root']]
        path = source['path'] if source.get('repository_relative') else BASE + source['path']
        require(path == ARM_PATHS[row['id']] and source['revision'] == FREEZES[path], 'wrong runtime root source')
        require(row['entry'] == 'run' and row['stratum'] == ('legacy' if row['id'] in STRATA['legacy'] else 'module'),
                'wrong runtime entry/stratum')
        require(list(row['adjacent']) == [item['name'] for item in arm_sources(row['id'])[1:]],
                'wrong runtime adjacent-source inventory')
    return packets


def _arm(arm):
    require(type(arm) is str and arm in ARM_IDS, 'unknown ablation arm')
    return arm


def _record(path, name):
    blob, text = _frozen(path)
    return dict(name=name, path=path, revision=FREEZES[path], git_blob=blob,
                text=text, kind='regular-file', mode='0644')


def arm_sources(arm):
    """Ordered relative logical filenames, text and immutable provenance."""
    arm = _arm(arm)
    path = ARM_PATHS[arm]
    records = [_record(path, 'source.vive')]
    if arm.endswith('M'):
        records.append(_record(str(PurePosixPath(path).parent / 'q.vive'), 'q.vive'))
    elif arm in ('A2', 'A3'):
        records.append(_record(str(PurePosixPath(path).parent / 'host_accessor_wrappers.vive'),
                               'host_accessor_wrappers.vive'))
    return records


def provider_sources():
    """Core provider closure, in checked loader order; no import rewrite."""
    return [_record(PROVIDER, PROVIDER), _record(HOST, HOST)]


def validate_source_inventory(arm, records):
    """Reject omitted, duplicate, reordered, extra or altered closure records."""
    require(type(records) is list and records == arm_sources(arm), 'changed exact Source closure inventory')
    return deepcopy(records)


def _apply(text, operations):
    for operation in operations:
        require(operation['kind'] == 'replace-exact-once' and type(operation['before']) is str and
                bool(operation['before']) and type(operation['after']) is str, 'invalid frozen replacement')
        require(text.count(operation['before']) == 1, 'missing/ambiguous frozen replacement')
        text = text.replace(operation['before'], operation['after'], 1)
    return text


def verify_materialization():
    """Replay frozen literal edits only; not a Source parse/admission test."""
    packets = load_contracts()
    result = {'L0': frozen_text(SOURCE)}
    for row in packets['materialization']['candidates']:
        text = _apply(result[row['base']], row['operations'])
        require(text == frozen_text(ARM_PATHS[row['id']]), 'candidate differs from exact frozen edits')
        result[row['id']] = text
    for row in packets['module_profile']['placements']:
        arm = row['id']
        require(arm in ('A0M', 'A1M'), 'unknown module marker arm')
        base = frozen_text(SOURCE if arm == 'A0M' else ARM_PATHS['A1'])
        require(row['edit'] == dict(before='module host_algorithm;\n',
                    after='module host_algorithm;\nimport q;\n', occurrences=1), 'changed marker edit')
        require(base.count(row['edit']['before']) == 1 and base.replace(row['edit']['before'], row['edit']['after'], 1)
                == frozen_text(ARM_PATHS[arm]), 'module control changes more than marker insertion')
    for arm in ARM_IDS:
        sources = arm_sources(arm)
        if arm.endswith('M'):
            require(sources[1]['text'] == 'module q;\n', 'marker bytes changed')
        elif arm in ('A2', 'A3'):
            require(sources[1]['text'] == frozen_text(WRAPPERS), 'wrapper copy is not exact W')
    return True


def _legacy_declarations():
    """Extract this pinned file's flat literal declarations, not Source grammar."""
    source = frozen_text(SOURCE)
    domains = {name: [int(low), int(high)] for name, low, high in
               re.findall(r'^(?:pub )?domain (\w+) = (\d+)\.\.(\d+);$', source, re.M)}
    sums = {}
    for name, body in re.findall(r'^(?:pub )?sum (\w+) \{ (.+) \}$', source, re.M):
        variants = []
        for part in body.split(', '):
            match = re.fullmatch(r'(\w+)(?:\((\w+)\))?', part)
            require(match is not None, 'unexpected frozen scalar declaration')
            variants.append([match[1], [] if match[2] is None else [match[2]]])
        sums[name] = variants
    require(domains == {'Count': [0, 4294967295], 'Code': [0, 2]} and sums == {
        'CountRead': [['Err', []], ['Ok', ['Count']]],
        'BitRead': [['Err', []], ['Ok', ['Bool']]],
        'Reply': [['Err', ['Code']], ['Ok', ['Code']]]}, 'changed legacy full declaration inventory')
    return domains, sums


def _fingerprint(contract):
    return hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def expected_api(arm, selected=True):
    """Independent selected/full oracle, including legacy private declarations."""
    arm = _arm(arm)
    require(type(selected) is bool, 'API scope must be a Boolean')
    packets = load_contracts()
    hosts = deepcopy(packets['source_plan']['host_schema'])
    domain = 'Code' if arm in STRATA['legacy'] else 'host_algorithm.Code'
    result = 'Reply' if arm in STRATA['legacy'] else 'host_algorithm.Reply'
    domains, sums = {domain: [0, 2]}, {result: [['Err', [domain]], ['Ok', [domain]]]}
    if arm in STRATA['legacy'] and not selected:
        domains, sums = _legacy_declarations()
    contract = dict(profile='scalar-0-readonly-host', module='host_algorithm', domains=domains,
        functions={'run': dict(parameters=[['order', {'host': 'Order'}], ['index', {'host': 'Index'}]],
                               result=result, access={'order': 'view', 'index': 'view'})},
        hosts=hosts, sums=sums)
    answer = dict(**contract, fingerprint=_fingerprint(contract))
    if arm in STRATA['module']:
        require(answer == packets['module_profile']['expected_api']['selected' if selected else 'full'],
                'module public contract differs from independent amendment')
    elif selected:
        require(answer['fingerprint'] == packets['module_profile']['derivation']['legacy_selected_fingerprint'],
                'legacy selected public contract changed')
    return answer


def public_contract():
    """Unchanged Core host/carrier contract, independently frozen in the design."""
    return deepcopy(load_contracts()['design']['semantic_contract'])


def behavior_rows():
    packets = load_contracts()
    rows = packets['behavior']['cases']
    require(len(rows) == 36 and [row['id'] for row in rows] == packets['algorithm']['original_behavior']['ids'],
            'changed original36 identity/order')
    require(all(row['expected']['ok'] is True and type(row['expected']['code']) is int and
                row['expected']['code'] in (0, 1, 2) for row in rows), 'invalid earlier literal code')
    return deepcopy(rows)


def controlled_rows():
    rows = load_contracts()['controlled']['histories']
    require(len(rows) == 14 and len({row['id'] for row in rows}) == 14 and
            [row['id'] for row in rows if row['cohort'] == 'count_wrapper'] == ['count-upper-bound'],
            'changed controlled14 identity/cohort')
    return deepcopy(rows)


def _filesystem_record(root, expected):
    root = Path(root).resolve(strict=True)
    logical = root / expected['path']
    for component in [logical, *logical.parents]:
        if component == root:
            break
        require(not component.is_symlink(), 'source path contains a symlink')
    info = logical.lstat()
    require(stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o644,
            'source kind/mode differs from regular 0644')
    require(logical.resolve(strict=True) == logical and logical.is_relative_to(root), 'source escapes canonical root')
    text = logical.read_text(encoding='utf-8')
    require(text.encode('utf-8') == logical.read_bytes(), 'source UTF-8/newline bytes changed')
    return dict(expected, text=text)


def validate_materialization(arm, root=ROOT):
    """Check selected source closure and common P/H/W bytes on disk."""
    verify_materialization()
    records = arm_sources(arm)
    actual = [_filesystem_record(root, row) for row in records]
    validate_source_inventory(arm, actual)
    for path in (PROVIDER, HOST, WRAPPERS):
        expected = _record(path, path)
        require(_filesystem_record(root, expected) == expected, 'changed common provider/host/wrapper bytes')
    return actual
