"""Private pre-body record classification; no registry changes or custody grant."""
from .model import fail
from .owned_products import _describe_product


def _local(checked, name):
    prefix = checked.module + '.'
    leaf = name[len(prefix):] if name.startswith(prefix) else name
    return leaf if '.' not in leaf else None


def separate(checked, records, tokens, fallback, public_names):
    """Separate copyable records from ordered one-owner field schemas."""
    owners = {name: [(i, kind) for i, (_, kind) in enumerate(record.fields)
                     if isinstance(kind, str) and kind in checked.resources]
              for name, record in records.items()}
    candidates = {name for name, fields in owners.items() if fields}
    scalar, schemas = {}, {}
    for name, record in records.items():
        token = tokens.get(name, fallback)
        if name not in candidates:
            if any(isinstance(kind, str) and kind in candidates for _, kind in record.fields):
                fail('S_UNSUPPORTED', 'owned products cannot be nested in records', token)
            scalar[name] = record
            continue
        if name in public_names:
            fail('S_VISIBILITY', 'owned products require private visibility', token)
        fields = tuple(record.fields)
        ordinary = (len(owners[name]) == 1 and owners[name][0][0] == 0 and 1 <= len(fields) <= 5)
        if not ordinary:
            fail('S_UNSUPPORTED', 'owned products require one first owner and bounded copyable metadata', token)
        owner = fields[0][1]
        if (_local(checked, name) is None or _local(checked, owner) is None or checked.resources[owner] is None or
                owner in getattr(checked, 'pending_resources', set()) | getattr(checked, 'operation_roots', set()) or
                getattr(checked, 'host_schemas', ())):
            fail('S_UNSUPPORTED', 'owned product requires a standalone ordinary private resource', token)
        for _, kind in fields[1:]:
            if (not isinstance(kind, str) or
                    (kind != 'Bool' and kind not in checked.domains and kind not in records) or
                    kind in candidates or _local(checked, kind) is None):
                fail('S_UNSUPPORTED', 'owned metadata requires local scalar domains, Bool or copyable records', token)
        schemas[name] = fields
    return scalar, schemas


def describe(checked, schemas):
    """After Core binding/finalizer validation, before body ownership admission.

    Registry keys retain canonical names; descriptors use local Source names.
    Caller has installed separated scalar records. This helper neither registers
    resources nor marks custody complete; checked.owned_records is caller-owned.
    """
    reserved = set().union(*(set(getattr(checked, key, {})) for key in
                            ('records', 'resources', 'domains', 'sums', 'functions')))
    reserved.update(schemas)
    reserved.update(leaf for n in tuple(reserved) if (leaf := _local(checked, n)) is not None)
    reserved.update(checked.resource_core_names.values())
    if checked.library is not None:
        interface = checked.library.provider.interface
        reserved.update(row['name'] for key in ('nominals', 'procedures') for row in interface[key])
    result, serial = {}, 0
    for name in sorted(schemas):
        while True:
            core = 'OwnedSurface' + str(serial); serial += 1
            generated = {core, *(core + suffix for suffix in ('_make', '_unpack', '_finish'))}
            if not generated & reserved:
                break
        fields = schemas[name]; owner_field, owner = fields[0]
        try:
            result[name] = _describe_product(checked, _local(checked, name), core_name=core, owner_field=owner_field,
                                             owner_nominal=owner, metadata=fields[1:])
        except ValueError as error:
            fail('S_UNSUPPORTED', str(error), checked.resources[owner])
        reserved.update(generated)
    return result
