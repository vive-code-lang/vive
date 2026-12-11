"""Checked declaration metadata used by Surface inspection and authoring tools."""
from copy import deepcopy
from pathlib import Path


def source_layout(envelope, files):
    """Retain Core's import redirects and namespace directories."""
    rows = envelope.get('aliases', [])
    if type(rows) is not list or any(
            type(row) is not list or len(row) != 2 or any(type(path) is not str for path in row)
            or not Path(row[0]).is_absolute() or '\0' in row[0] or row[1] not in files for row in rows):
        raise ValueError('provider aliases must bind absolute requests to loaded sources')
    roots = envelope.get('moduleRoots', [])
    if type(roots) is not list or any(
            type(path) is not str or '\0' in path or not Path(path).is_absolute() for path in roots):
        raise ValueError('module roots must be absolute directory paths')
    return tuple((request, target) for request, target in rows), tuple(roots)


def validate_interface(interface):
    if not isinstance(interface, dict) or any(
        not isinstance(interface.get(key), list) or any(
            not isinstance(item, dict) or not isinstance(item.get('name'), str)
            for item in interface[key]) for key in ('procedures', 'nominals')):
        raise RuntimeError('Core declaration query returned an unsupported envelope')
    # Preserve every field, nested type and list order. Core owns their meaning.
    return interface


def select_declarations(interface, names):
    """Select checked metadata without widening visibility or granting admission.

    Preserve provider order, all fields and transitive named-type dependencies.
    Call only after a fresh successful query; this is not a cache or checker.
    """
    if isinstance(names, str):
        raise ValueError('select a sequence of distinct declaration names')
    names = tuple(names)
    if not names or any(not isinstance(name, str) or not name for name in names):
        raise ValueError('select nonempty declaration names')
    wanted = set(names)
    if len(wanted) != len(names):
        raise ValueError('select distinct declaration names')

    def index(rows):
        result = {}
        for row in rows:
            name = row.get('name')
            if not isinstance(name, str) or not name or name in result:
                raise ValueError('ambiguous or malformed checked declaration')
            result[name] = row
        return result

    procedures = index(interface['procedures'])
    nominals = index(interface['nominals'])
    for name in names:
        if name not in procedures:
            raise ValueError('declaration not visible in checked query: '+name)

    def references(value):
        pending = [value]
        while pending:
            item = pending.pop()
            if isinstance(item, dict):
                if item.get('kind') in ('nominal', 'host-record'):
                    name = item.get('name')
                    if not isinstance(name, str) or not name:
                        raise ValueError('malformed nominal dependency')
                    yield name
                pending.extend(item.values())
            elif isinstance(item, list):
                pending.extend(item)

    selected = [p for p in interface['procedures'] if p['name'] in wanted]
    # Unknown envelope facts survive too; retain any nominal dependencies they
    # carry, without interpreting their meaning or inspecting private fields.
    envelope = {key: value for key, value in interface.items() if key not in ('procedures', 'nominals')}
    pending = set(references([selected, envelope])); used = set()
    while pending:
        name = pending.pop()
        if name not in nominals:
            raise ValueError('missing nominal declaration: '+name)
        used.add(name)
        pending.update(set(references(nominals[name])) - used)
    result = deepcopy(envelope)
    result['procedures'] = deepcopy(selected)
    result['nominals'] = deepcopy([n for n in interface['nominals'] if n['name'] in used])
    return result


def select_operations(interface, names):
    """Qualify the selected closed operation frames while preserving all projection fields."""
    from surface.tools.native_frontend import request
    names = tuple(names)
    selected = select_declarations(interface, names)
    try:
        request('authoring-operations', path='', providerInterface=selected, entries=list(names))
    except RuntimeError as error:
        raise ValueError(str(error)) from error
    return selected
