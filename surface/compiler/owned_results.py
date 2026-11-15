"""Pre-body product Result descriptors; no Source admission or registry mutation.

Products must already come from owned_records.describe. These projections retain
shared product/instance metadata and confer no custody or provenance authority.
"""
from dataclasses import dataclass

from .model import ResultType
from .owned_products import OwnedProduct


@dataclass(frozen=True)
class OwnedResult:
    kind: ResultType
    product: OwnedProduct
    core_name: str


def describe(checked, kinds):
    """Select exact product successes and scalar/Bool errors after Core binding."""
    selected = {}
    for kind in kinds:
        if (not isinstance(kind, ResultType) or not isinstance(kind.ok, str) or
                not isinstance(kind.err, str)):
            raise ValueError('owned result requires a direct Result with named payloads')
        product = checked.owned_records.get(kind.ok)
        if not isinstance(product, OwnedProduct):
            raise ValueError('owned result success requires an exact described product')
        if kind.err != 'Bool' and kind.err not in checked.domains:
            raise ValueError('owned result error requires a scalar domain or Bool')
        selected[kind] = product
    reserved = set().union(*(set(getattr(checked, name, {})) for name in
                            ('domains', 'resources', 'records', 'sums', 'functions', 'owned_records')))
    for product in checked.owned_records.values():
        reserved.update(product.core_name + suffix for suffix in ('', '_make', '_unpack', '_finish'))
    reserved.update(getattr(checked, 'resource_core_names', {}).values())
    if checked.library is not None:
        interface = checked.library.provider.interface
        reserved.update(row['name'] for key in ('nominals', 'procedures') for row in interface[key])
    reserved.update(name.rsplit('.', 1)[-1] for name in tuple(reserved))
    result, serial = {}, 0
    for kind in sorted(selected, key=lambda kind: (kind.ok, kind.err)):
        while True:
            name = 'OwnedResultSurface' + str(serial)
            serial += 1
            if name not in reserved:
                break
        result[kind] = OwnedResult(kind, selected[kind], name)
        reserved.add(name)
    return result


def definitions(checked):
    """Render private typed variants; the caller installs the selected registry."""
    return [f'private variant {value.core_name} = Ok value:{value.product.core_name} | Err error:word'
            for value in sorted(getattr(checked, 'owned_results', {}).values(), key=lambda value: value.core_name)]
