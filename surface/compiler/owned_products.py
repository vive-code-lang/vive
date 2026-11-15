"""Internal private-product descriptors; no grammar, custody execution or ABI grant.

The caller supplies an admitted Checked model. Its flags and projection objects
are preconditions, not security or metadata-provenance attestations. Frozen
descriptor fields retain a shared Instance projection; they do not promise deep
immutability or freshness of that projection.
"""
from dataclasses import dataclass
import re

from .core_calls import OwnerCall
from .core_instances import Instance
from .model import RecordType

_NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*\Z')
_CORE_NAME = re.compile(r'Owned[A-Za-z0-9_]{1,48}\Z')
_BUFFER = {'kind': 'buffer', 'element': {'kind': 'word'}}


def _require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class MetadataField:
    name: str
    kind: str
    bounds: tuple | None
    width: int = 1
    leaf_types: tuple = ()


@dataclass(frozen=True)
class OwnedProduct:
    module: str
    name: str
    core_name: str
    owner_field: str
    owner_nominal: str
    terminal_name: str
    terminal: OwnerCall
    instance: Instance
    metadata: tuple
    private = True
    owner_duties = 1
    copyable = False
    implicit_drop = False

    @property
    def logical_fields(self):
        return ((self.owner_field, self.owner_nominal), *tuple((f.name, f.kind) for f in self.metadata))

    @property
    def core_fields(self):
        return (('child', 'buffer<word>'), *tuple((f'm{i}', 'word') for i in range(self.metadata_words)))

    @property
    def metadata_words(self):
        return sum(field.width for field in self.metadata)

    @property
    def core_type(self):
        return dict(kind='nominal', name=self.core_name, arguments=[])

    @property
    def source_singletons(self):
        return self.terminal.constants


def check_product(checked, name, *, core_name, owner_field, owner_nominal, metadata=(), public=False):
    """Select one ordinary buffer owner and at most four copyable scalar leaves.

    Metadata retains exact Source domains and guards; physical word fields do
    not validate values or erase those contracts. No registry is modified.
    """
    _require(getattr(checked, '_ownership_validated', False) is True, 'require completed ordinary ownership admission')
    return _describe_product(checked, name, core_name=core_name, owner_field=owner_field,
                             owner_nominal=owner_nominal, metadata=metadata, public=public)


def _describe_product(checked, name, *, core_name, owner_field, owner_nominal, metadata=(), public=False):
    """Private typed phase: Core bindings validated; body custody remains pending."""
    _require(public is False, 'only private products are selected')
    _require(isinstance(name, str) and _NAME.fullmatch(name) and
             isinstance(core_name, str) and _CORE_NAME.fullmatch(core_name), 'invalid private product identity')
    _require(not any(name in getattr(checked, key, {}) for key in ('records', 'resources', 'domains', 'sums', 'functions')),
             'product identity collides with an existing declaration')
    _require(isinstance(owner_field, str) and _NAME.fullmatch(owner_field), 'invalid owner field')
    _require(owner_nominal in checked.resources and checked.resources[owner_nominal] is not None and
             owner_nominal not in checked.pending_resources | checked.operation_roots,
             'require an ordinary resource with a declared terminal')
    _require(not checked.host_schemas, 'host composition requires a separate profile')
    terminal_name = checked.resources[owner_nominal].text
    terminal, instance = checked.externals.get(terminal_name), checked.core_instances.get(terminal_name)
    _require(type(terminal) is OwnerCall and type(instance) is Instance, 'require the declared checked instance terminal')
    _require(terminal.nominal == owner_nominal and terminal.mode == 'take' and
             terminal.inputs == terminal.formals == (terminal.owner,) and terminal.occupancy == ((True, False, False),) and
             terminal.success is None and terminal.error is None and terminal.procedure == instance.callee,
             'declared terminal must consume exactly this owner without extra physical ports')
    ty, spelling = instance.terminal_type()
    _require(ty == _BUFFER and spelling == 'buffer<word>' and len(instance.procedure['formals']) == 1 and
             instance.procedure['formals'][0]['name'] == terminal.owner and
             all(type(instance.procedure['formals'][0][key]) is bool for key in ('entry', 'ok', 'err')) and
             all(type(bit) is bool for row in terminal.occupancy for bit in row) and
             checked.resource_core_types.get(owner_nominal) == _BUFFER and
             checked.resource_core_names.get(owner_nominal) == spelling, 'require the checked buffer representation')
    _require(type(terminal.constants) is tuple and len(terminal.constants) == 2 and
             all(type(n) is int and 0 <= n < 2**64 for n in terminal.constants), 'require separate Source word singletons')
    _require(type(metadata) in (tuple, list) and len(metadata) <= 4, 'metadata requires zero to four copyable fields')
    fields, seen, words = [], {owner_field}, 0
    local = lambda kind: '.' not in kind.removeprefix(checked.module + '.')
    for row in metadata:
        _require(type(row) in (tuple, list) and len(row) == 2, 'metadata requires name/contract pairs')
        field, kind = row
        _require(isinstance(field, str) and _NAME.fullmatch(field) and field not in seen, 'duplicate or invalid field')
        _require(isinstance(kind, str) and local(kind), 'metadata requires a local declared contract')
        record = checked.records.get(kind)
        if record is not None:
            _require(type(record) is RecordType and record.name == kind and record.leaf_types,
                     'metadata record requires a prepared nonempty copyable layout')
            leaves, bounds = record.leaf_types, None
        else:
            _require(kind == 'Bool' or kind in checked.domains, 'metadata must be a scalar domain, Bool or copyable record')
            leaves = (kind,)
            bounds = (0, 1) if kind == 'Bool' else tuple(checked.domains[kind])
        for leaf in leaves:
            _require(isinstance(leaf, str) and local(leaf) and (leaf == 'Bool' or leaf in checked.domains),
                     'metadata record leaves require local scalar domains or Bool')
            interval = (0, 1) if leaf == 'Bool' else tuple(checked.domains[leaf])
            _require(len(interval) == 2 and all(type(n) is int for n in interval) and interval[0] <= interval[1],
                     'invalid admitted scalar bounds')
        words += len(leaves)
        _require(words <= 4, 'metadata requires at most four flattened scalar leaves')
        seen.add(field); fields.append(MetadataField(field, kind, bounds, len(leaves), tuple(leaves)))
    return OwnedProduct(checked.module, name, core_name, owner_field, owner_nominal,
                        terminal_name, terminal, instance, tuple(fields))
