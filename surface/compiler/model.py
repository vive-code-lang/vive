"""Shared source locations, diagnostics, syntax nodes and Surface types."""
from dataclasses import dataclass, field

MAX_DOMAIN = 2**32 - 1  # Existing count/raw-adapter profile limit.
MAX_NUMERIC = 2**64 - 1  # Ordinary declared nonnegative numeric domains.
PROFILE = 'scalar-0'


@dataclass
class Token:
    text: str
    line: int
    column: int
    source: str | None = None


class Diagnostic(Exception):
    def __init__(self, code, message, token):
        self.code, self.message, self.token = code, message, token
        super().__init__(f'{token.line}:{token.column}: {code}: {message}')

    def record(self):
        result = dict(code=self.code, message=self.message,
                      line=self.token.line, column=self.token.column)
        if self.token.source is not None:
            result['source'] = self.token.source
        return result


def fail(code, message, token):
    raise Diagnostic(code, message, token)


@dataclass(frozen=True)
class HostType:
    """An explicit host-record reference; parsing grants no host authority."""
    name: str

    def api(self):
        return {'host': self.name}

    def __str__(self):
        return f'host {self.name}'


@dataclass(frozen=True)
class MutableBytesType:
    """Whole incoming writable descriptor; never interchangeable with bytes."""
    def api(self):
        return 'Bytes'

    def __str__(self):
        return 'Bytes'


@dataclass(frozen=True)
class HostCaptureType:
    """Internal function-local descriptor, never an incoming host argument."""
    kind: str
    name: str
    root: str

    @property
    def core(self):
        return self.name if self.kind == 'host-record' else 'slice.' + self.name

    def shape(self):
        if self.kind == 'host-record':
            return {'kind': self.kind, 'name': self.name}
        element = {'kind': 'str'} if self.name == 'str' else {'kind': 'host-record', 'name': self.name}
        return {'kind': self.kind, 'element': element}

    def __str__(self):
        return 'view ' + self.core


class Type:
    def __init__(self, name=None):
        self.parent = self
        self.name = name

    def root(self):
        root = self
        while root.parent is not root:
            root = root.parent
        current = self
        while current.parent is not current:
            parent = current.parent
            current.parent = root
            current = parent
        return root


def unify(a, b, token):
    a, b = a.root(), b.root()
    if a is b:
        return
    if a.name and b.name and a.name != b.name:
        fail('S_TYPE', f'incompatible contracts {a.name} and {b.name}; use an explicit conversion', token)
    a.parent = b
    b.name = b.name or a.name


@dataclass
class Node:
    kind: str
    token: Token
    value: object = None
    children: list = field(default_factory=list)
    type: Type = field(default_factory=Type)
    binding: object = None
    constant: object = None
    constructor: str | None = None

    @property
    def constructor_name(self):
        # Module resolution preserves a bare contextual tag independently from
        # its lexical function/domain target. Qualified calls have no such tag.
        return self.constructor if self.constructor is not None else self.value


@dataclass(eq=False)
class Binding:
    name: str
    token: Token
    type: Type


@dataclass(frozen=True)
class RecordType:
    """A closed nominal scalar product; no tag or independent identity."""
    name: str
    fields: tuple
    leaf_types: tuple = ()

    @property
    def width(self):
        return len(self.leaf_types) if self.leaf_types else len(self.fields)

    def __str__(self):
        return self.name

    def api(self):
        return self.name


class OutcomeType:
    @property
    def width(self):
        layouts = getattr(self, 'layouts', ())
        return 1 + max(map(len, layouts)) if layouts else 1 + max(len(types) for _, types in self.variants())

    def payloads(self, tag):
        return dict(self.variants()).get(tag)


@dataclass(frozen=True)
class ResultType(OutcomeType):
    ok: str
    err: str
    layouts: tuple = field(default=(), compare=False, repr=False)

    def api(self):
        return {'Result': [self.ok, self.err]}

    def __str__(self):
        return f'Result[{self.ok},{self.err}]'

    def variants(self):
        return (('Ok', (self.ok,)), ('Err', (self.err,)))


@dataclass(frozen=True)
class SumType(OutcomeType):
    name: str
    alternatives: tuple
    layouts: tuple = field(default=(), compare=False, repr=False)

    def variants(self):
        return self.alternatives

    def api(self):
        return self.name

    def __str__(self):
        return self.name


@dataclass
class Forwarding:
    target: Token
    bindings: list
    start: Token
    end: Token
    branches: object | None = None


@dataclass
class CoreTarget:
    token: Token
    arguments: tuple


@dataclass
class Function:
    name: str
    token: Token
    public: bool
    params: list
    result: str | OutcomeType | RecordType | HostType | None
    body: list | None
    bindings: list = field(default_factory=list)
    parameter_types: list = field(default_factory=list)
    modes: dict = field(default_factory=dict)
    annotations: dict = field(default_factory=dict)
    forwarding: Forwarding | None = None
    core_target: CoreTarget | None = None
    module_only: bool = False
    lexical: object | None = None
    body_span: tuple[Token, Token] | None = None
    projection_origin: dict | None = None
    declared_effects: tuple[str, ...] | None = None
    source_exported: bool = False
    exit_projection: dict | None = None
