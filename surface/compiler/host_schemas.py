"""Selected public host schemas from a fresh checked Core projection.

This validates the supported metadata shape, not the provenance of a forged
reply. Core's successful checked query and visibility remain authoritative.
Neither the host marker nor this catalogue grants Source construction,
projection, copying, lifetime, getter-purity or native-target guarantees.
"""
from copy import deepcopy


def _name(value):
    if (not isinstance(value, str) or not value or '\x00' in value or
            any(char.isspace() for char in value)):
        raise ValueError('host schemas require nonempty Core declaration names')
    return value


def _host_type(ty):
    """Validate the exact admitted Core type and return named dependencies."""
    if not isinstance(ty, dict):
        raise ValueError('malformed Core host field type')
    kind = ty.get('kind')
    if kind in ('word', 'bool', 'str') and set(ty) == {'kind'}:
        return ()
    if kind == 'host-record' and set(ty) == {'kind', 'name'}:
        return (_name(ty['name']),)
    if kind == 'host-slice' and set(ty) == {'kind', 'element'}:
        element = ty['element']
        if isinstance(element, dict):
            if element == {'kind': 'str'}:
                return ()
            if (element.get('kind') == 'host-record' and
                    set(element) == {'kind', 'name'}):
                return (_name(element['name']),)
    raise ValueError('unsupported or malformed Core host field type')


def _schema(row):
    name = row['name']
    if row.get('hostView') is not True:
        raise ValueError(f'{name}: requires the exact checked hostView marker')
    if not isinstance(row.get('params'), list) or row['params']:
        raise ValueError(f'{name}: host schemas must be nongeneric')
    if row.get('resource') is not False or row.get('hostOwned') is not False:
        raise ValueError(f'{name}: owners and resources are not borrowed host schemas')
    if 'anchor' not in row or row['anchor'] is not None or any(
            row.get(key) is not None for key in
            ('anchorView', 'anchorField', 'pairedRoots', 'pairedFields')):
        raise ValueError(f'{name}: scoped host schemas are unsupported')
    # In the checked public projection this is the public availability guard.
    # It cannot establish host identity or grant Source pack/unpack permission.
    if row.get('constructible') is not True:
        raise ValueError(f'{name}: requires a complete available public schema')
    alternatives = row.get('alternatives', [])
    if not isinstance(alternatives, list) or alternatives:
        raise ValueError(f'{name}: host alternatives are unsupported')
    fields = row.get('fields')
    if not isinstance(fields, list):
        raise ValueError(f'{name}: requires checked public fields')
    names = set()
    public_fields = []
    dependencies = []
    for field in fields:
        if not isinstance(field, dict) or set(field) != {'name', 'ty'}:
            raise ValueError(f'{name}: malformed or unsupported host field metadata')
        field_name = _name(field['name'])
        if field_name in names:
            raise ValueError(f'{name}: duplicate host field name: {field_name}')
        names.add(field_name)
        dependencies.extend(_host_type(field['ty']))
        public_fields.append({'name': field_name, 'type': deepcopy(field['ty'])})
    return {'name': name, 'hostView': True, 'fields': public_fields}, dependencies


def build_host_schemas(interface, roots):
    """Return the selected public host closure in provider declaration order.

    ``roots`` is a non-string iterable of exact Core names; repeats coalesce.
    All selected and transitive records require explicit checked host authority
    and complete public schemas, including empty records. Unrelated nominal
    contents and procedure formals confer no authority and are not traversed.
    Duplicate nominal names are always ambiguous. Returned types are independent
    copies, so callers cannot mutate the provider or another catalogue result.
    """
    if not isinstance(interface, dict) or not isinstance(interface.get('nominals'), list):
        raise ValueError('requires a checked Core nominal catalogue')
    if isinstance(roots, (str, bytes)):
        raise ValueError('select host roots as an iterable of declaration names')
    try:
        requested = tuple(roots)
    except TypeError as error:
        raise ValueError('select host roots as an iterable of declaration names') from error
    pending = list(dict.fromkeys(_name(name) for name in requested))
    catalog = {}
    for row in interface['nominals']:
        if not isinstance(row, dict):
            raise ValueError('malformed Core nominal declaration')
        name = _name(row.get('name'))
        if name in catalog:
            raise ValueError(f'ambiguous Core nominal declaration: {name}')
        catalog[name] = row
    selected = {}
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        if name not in catalog:
            raise ValueError(f'missing checked public host schema: {name}')
        schema, dependencies = _schema(catalog[name])
        selected[name] = schema
        pending.extend(dependencies)
    return [selected[name] for name in catalog if name in selected]
