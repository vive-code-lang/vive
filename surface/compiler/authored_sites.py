"""Internal authored-site correspondence; no admission or process launch here.

The caller supplies a complete normally validated Checked and the exact source.
This module maps authored identity to checked objects. It certifies no custody
state, source/provider freshness, client Core admission or runtime behavior.
"""
from dataclasses import dataclass, fields, is_dataclass
from enum import Enum


class AuthoredIndexError(ValueError):
    def __init__(self, reason, message):
        self.reason = reason
        super().__init__(message)


class _ObjectRef:
    """Private alias comparison, never an authored ID or serialized basis."""
    def __init__(self, value):
        self.value = value

    def __eq__(self, other):
        return isinstance(other, _ObjectRef) and self.value is other.value


def _checked_snapshot(checked):
    """Freeze the model read by ownership/selected facts, not external files.

    Root Type names ignore harmless union-find path compression. Actual object
    associations and copied field values detect in-memory mutation after index
    construction; this is not the future source/provider/compiler freshness seal.
    """
    from .model import Binding, Function, Node, Type
    def freeze(value):
        # A flat event stream bounds host stack use for generated continuation
        # trees. Merely freezing iteratively into nested tuples would still make
        # snapshot equality recurse through that same unbounded tree depth.
        output, active = [], set()
        pending = [('visit', value)]
        while pending:
            operation, item = pending.pop()
            if operation == 'leave':
                active.remove(item)
                output.append(('leave',))
                continue
            if operation == 'field':
                output.append(('field', item))
                continue
            if item is None or type(item) in (str, int, bool):
                output.append(('scalar', type(item), item))
                continue
            if isinstance(item, Type):
                output.append(('type', _ObjectRef(item)))
                pending.append(('visit', item.root().name))
                continue
            if isinstance(item, Enum):
                output.append(('enum', type(item)))
                pending.append(('visit', item.value))
                continue
            identity = id(item)
            if identity in active:
                _fail('correspondence', 'cyclic checked model cannot be indexed')
            active.add(identity)
            pending.append(('leave', identity))
            if isinstance(item, dict):
                output.append(('container', dict, len(item)))
                for key, child in reversed(tuple(item.items())):
                    pending.append(('visit', child))
                    pending.append(('visit', key))
            elif isinstance(item, (list, tuple, set, frozenset)):
                output.append(('container', type(item), len(item)))
                pending.extend(('visit', child) for child in reversed(tuple(item)))
            elif is_dataclass(item):
                alias = _ObjectRef(item) if isinstance(item, (Binding, Function, Node)) else None
                output.append(('dataclass', type(item), alias))
                for field in reversed(fields(item)):
                    pending.append(('visit', getattr(item, field.name)))
                    pending.append(('field', field.name))
            else:
                _fail('profile', 'unsupported checked metadata in custody index')
        return tuple(output)

    names = ('source', 'module', 'domains', 'sums', 'records', 'resources', 'source_profile',
             'count_resource_profile', 'count_resource_owner_limit', 'functions', 'externals', 'calls',
             'variant_bindings', 'variant_providers', 'variant_types',
             'host_schemas', 'core_instances', 'has_word_spans', 'window_callers',
             'pending_resources', 'operation_sinks', 'operation_functions',
             'operation_roots', 'operation_parameters', 'single_owner_functions', '_ownership_validated')
    return tuple((name, freeze(getattr(checked, name))) for name in names)


def _fail(reason, message):
    raise AuthoredIndexError(reason, message)


def _span(token):
    return (token.line, token.column, token.line, token.column + len(token.text))


def _same_token(authored, checked, source_name):
    return (_span(authored) == _span(checked) and authored.text == checked.text
            and checked.source in (None, source_name))


def _exact_span(value):
    if (not isinstance(value, (list, tuple)) or len(value) != 4
            or any(type(part) is not int or part < 1 for part in value)
            or value[0] != value[2] or value[1] >= value[3]):
        _fail('selection', 'selection needs an exact single-token span')
    return tuple(value)


@dataclass(frozen=True)
class FunctionSite:
    function: object
    ordinal: int
    name_span: tuple
    unavailable_reason: str | None = None


@dataclass(frozen=True)
class BindingSite:
    function: object
    binding: object
    ordinal: int
    name_span: tuple
    mode: str | None
    authored_name: str | None = None


@dataclass(frozen=True)
class StatementSite:
    function: object
    node: object
    ordinal: int
    head_span: tuple
    kind: str
    visible: tuple


class AuthoredIndex:
    def __init__(self, source_name, functions, bindings, statements, checked):
        self.source_name = source_name
        self.functions = tuple(functions)
        self.bindings = tuple(bindings)
        self.statements = tuple(statements)
        self._checked = checked
        self._snapshot = _checked_snapshot(checked)

    def require_current(self, checked):
        if checked is not self._checked or _checked_snapshot(checked) != self._snapshot:
            _fail('stale-model', 'checked custody model changed after authored indexing')

    def _function_site(self, function):
        matches = [site for site in self.functions if site.function is function]
        if len(matches) != 1:
            _fail('correspondence', 'function is not uniquely indexed')
        return matches[0]

    def _statement_site(self, function, node):
        function_site = self._function_site(function)
        if function_site.unavailable_reason:
            _fail(function_site.unavailable_reason, 'function has no plain authored site mapping')
        matches = [site for site in self.statements
                   if site.function is function and site.node is node]
        if len(matches) != 1:
            _fail('correspondence', 'statement is not uniquely indexed')
        return matches[0]

    def function_ref(self, function):
        site = self._function_site(function)
        return dict(file=self.source_name, ordinal=site.ordinal,
                    name_span=list(site.name_span), name=function.token.text)

    def binding_ref(self, binding):
        matches = [site for site in self.bindings if site.binding is binding]
        if len(matches) != 1:
            _fail('correspondence', 'Binding is not uniquely authored in the indexed profile')
        site = matches[0]
        return dict(function=self.function_ref(site.function), ordinal=site.ordinal,
                    name_span=list(site.name_span), name=self.binding_name(binding),
                    type=str(binding.type.root().name), mode=site.mode)

    def binding_name(self, binding):
        matches = [site for site in self.bindings if site.binding is binding]
        if len(matches) != 1:
            _fail('correspondence', 'Binding has no unique authored spelling')
        return matches[0].authored_name if matches[0].authored_name is not None else binding.name

    def statement_ref(self, function, node):
        site = self._statement_site(function, node)
        return dict(function=self.function_ref(function), ordinal=site.ordinal,
                    head_span=list(site.head_span), kind=site.kind)

    def visible_bindings(self, function, node):
        return dict(self._statement_site(function, node).visible)

    def select(self, function_ordinal, function_span, statement_ordinal, head_span):
        if (type(function_ordinal) is not int or type(statement_ordinal) is not int
                or function_ordinal < 0 or statement_ordinal < 0):
            _fail('selection', 'selection ordinals must be nonnegative integers')
        function_span, head_span = _exact_span(function_span), _exact_span(head_span)
        matches = [site for site in self.functions if site.ordinal == function_ordinal
                   and site.name_span == function_span]
        if len(matches) != 1:
            _fail('selection', 'function ordinal and span do not select one declaration')
        function = matches[0]
        if function.unavailable_reason:
            _fail(function.unavailable_reason, 'selected function has generated or unsupported origins')
        matches = [site for site in self.statements if site.function is function.function
                   and site.ordinal == statement_ordinal and site.head_span == head_span]
        if len(matches) != 1:
            _fail('selection', 'statement ordinal and span do not select one authored entry')
        return matches[0]


def _nested_blocks(node):
    if node.kind == 'if':
        return node.children[1:]
    if node.kind in ('while', 'for'):
        return [node.children[1]]
    if node.kind == 'match':
        return [arm.children for arm in node.value]
    return []


def _unavailable(function):
    if any(getattr(function, field, None) is not None
           for field in ('forwarding', 'lexical', 'projection_origin')):
        return 'generated-origin'
    def walk(nodes):
        for node in nodes:
            if node.kind == 'failure_scope':
                return 'ambiguous-origin'
            if node.kind not in {'bind', 'assign', 'return', 'if', 'match',
                                 'for', 'while', 'break', 'continue'}:
                return 'unsupported-statement'
            for block in _nested_blocks(node):
                reason = walk(block)
                if reason:
                    return reason
        return None
    return walk(function.body or [])


def index_authored(source, checked, *, source_name):
    """Index one fresh standalone ordinary source; never invoke check/probe.

    IDs use fresh authored ordinals/spans. Internal correspondence uses unique
    declaration anchors, checked Binding references and paired tree structure.
    Raw fn.bindings positions, display names and process IDs are not identities.
    The selected collector separately enforces its one-live-owner fact profile.
    """
    from surface.compiler.core_calls import TransitionCall, VariantCall
    from surface.compiler.failure_scopes import _Parser
    from surface.compiler.model import Diagnostic

    if getattr(checked, '_ownership_validated', None) is not True:
        _fail('not-normal-checked', 'complete normal ownership validation is required')
    if not isinstance(source, str) or getattr(checked, 'source', None) != source:
        _fail('source-mismatch', 'authored and checked source bytes must match')
    if not isinstance(source_name, str) or not source_name:
        _fail('source-name', 'caller must name the captured standalone source')
    try:
        parser = _Parser(source, allow_imports=True, source_name=source_name,
                         experimental_byte_views=checked.source_profile.value == 'readonly-bytes')
        module, _, authored_functions = parser.parse()
    except Diagnostic as error:
        raise AuthoredIndexError('authored-parse', str(error)) from error
    if parser.imports or module != checked.module:
        _fail('profile', 'index requires one standalone authored module')
    if any(_unavailable(fn) == 'ambiguous-origin' for fn in authored_functions.values()):
        _fail('ambiguous-origin', 'marked units require a proven expanded-entry correspondence')
    if (len(parser.resources) > 1 or parser.public.intersection(parser.resources)
            or any(terminal is None for terminal in parser.resources.values())
            or parser.core_projection_groups
            or any(getattr(checked, field, ()) for field in
                   ('host_schemas', 'pending_resources', 'operation_functions', 'core_instances'))
            or checked.interface_profile(checked.functions.values()) != 'scalar-0'
            or any(checked.owns(kind) for kind in checked.sums.values())
            or any(checked.owns(binding.type.root().name)
                   for fn in checked.functions.values() for binding in fn.bindings)
            or any(fn.body is not None and checked.owns(fn.result)
                   for fn in checked.functions.values())
            or any(isinstance(plan, (TransitionCall, VariantCall))
                   for plan in (*checked.externals.values(), *checked.variant_providers.values()))
            or any(fn.core_target is not None for fn in authored_functions.values())):
        _fail('profile', 'index supports only the ordinary private single-family profile')
    # Mere module_graph/module_sources metadata does not imply imports.
    checked_functions = tuple(checked.functions.values())
    if len(checked_functions) != len(authored_functions):
        _fail('generated-origin', 'checked function inventory differs from authored declarations')

    function_sites, binding_sites, statement_sites = [], [], []
    for ordinal, authored in enumerate(authored_functions.values()):
        matches = [fn for fn in checked_functions
                   if _same_token(authored.token, fn.token, source_name)]
        if len(matches) != 1:
            _fail('correspondence', 'function declaration has no unique checked counterpart')
        function = matches[0]
        unavailable = _unavailable(authored)
        function_sites.append(FunctionSite(function, ordinal, _span(authored.token), unavailable))
        if unavailable:
            continue
        if (len(authored.params) != len(function.params)
                or (authored.body is None) != (function.body is None)):
            _fail('correspondence', 'function declaration/body shape changed during checking')
        local_bindings, local_statements = [], []

        def declare(token, mode=None):
            matches = [binding for binding in function.bindings
                       if _same_token(token, binding.token, source_name)]
            if len(matches) != 1:
                _fail('correspondence', 'authored declaration has no unique checked Binding')
            binding = matches[0]
            if any(site.binding is binding for site in local_bindings):
                _fail('correspondence', 'one checked Binding maps to multiple authored declarations')
            local_bindings.append(BindingSite(function, binding, len(local_bindings), _span(token), mode))
            return binding

        visible = {}
        for (token, _), (checked_token, _) in zip(authored.params, function.params):
            if not _same_token(token, checked_token, source_name):
                _fail('correspondence', 'parameter declaration order or anchor changed')
            visible[token.text] = declare(token, authored.modes.get(token.text))

        def expression(left, right, environment):
            kind_ok = (left.kind == right.kind or
                       left.kind == 'call' and right.kind in ('convert', 'result'))
            if (not kind_ok or not _same_token(left.token, right.token, source_name)
                    or type(left.value) is not type(right.value) or left.value != right.value
                    or len(left.children) != len(right.children)):
                _fail('correspondence', 'checked expression differs from its authored tree')
            if left.kind == 'name' and right.binding is not environment.get(left.value):
                _fail('correspondence', 'checked name does not resolve to its exact authored Binding')
            for a, b in zip(left.children, right.children):
                expression(a, b, environment)

        def block(authored_nodes, checked_nodes, environment):
            environment = dict(environment)
            if len(authored_nodes) != len(checked_nodes):
                _fail('correspondence', 'generated or missing statement in a plain authored block')
            for left, right in zip(authored_nodes, checked_nodes):
                normalized = 'match' if right.kind in ('owner_match', 'transition_match') else right.kind
                if (normalized != left.kind or not _same_token(left.token, right.token, source_name)
                        or len(left.children) != len(right.children)):
                    _fail('correspondence', 'statement kind, order or origin is not uniquely authored')
                if any(site.node is right for site in local_statements):
                    _fail('correspondence', 'checked statement appears at multiple authored positions')
                local_statements.append(StatementSite(function, right, len(local_statements),
                    _span(left.token), left.kind, tuple(environment.items())))
                if left.kind in ('bind', 'assign', 'return'):
                    expression(left.children[0], right.children[0], environment)
                    if left.kind == 'bind':
                        binding = declare(left.token)
                        if right.binding is not binding:
                            _fail('correspondence', 'bind statement targets another checked Binding')
                        environment[left.token.text] = binding
                    elif left.kind == 'assign' and right.binding is not environment.get(left.token.text):
                        _fail('correspondence', 'assignment does not target its visible authored Binding')
                elif left.kind == 'if':
                    if len(right.children) != 3:
                        _fail('correspondence', 'if branch shape differs')
                    expression(left.children[0], right.children[0], environment)
                    for a, b in zip(left.children[1:], right.children[1:]):
                        block(a, b, environment)
                elif left.kind in ('for', 'while'):
                    if len(right.children) != 2:
                        _fail('correspondence', 'loop shape differs')
                    expression(left.children[0], right.children[0], environment)
                    inner = dict(environment)
                    if left.kind == 'for':
                        if not _same_token(left.value, right.value, source_name):
                            _fail('correspondence', 'count index anchor changed')
                        binding = declare(left.value)
                        if right.binding is not binding:
                            _fail('correspondence', 'count index is not its authored Binding')
                        inner[left.value.text] = binding
                    block(left.children[1], right.children[1], inner)
                elif left.kind == 'match':
                    expression(left.children[0], right.children[0], environment)
                    if len(left.value) != len(right.value):
                        _fail('correspondence', 'match arm count differs')
                    for a, b in zip(left.value, right.value):
                        if (b.kind != 'arm' or not _same_token(a.token, b.token, source_name)
                                or len(a.value) != len(b.value) or len(a.value) != len(b.binding)):
                            _fail('correspondence', 'match arm order or payload shape differs')
                        inner = dict(environment)
                        for token, checked_token, binding in zip(a.value, b.value, b.binding):
                            if not _same_token(token, checked_token, source_name):
                                _fail('correspondence', 'match payload anchor changed')
                            if token.text == '_':
                                if binding is not None:
                                    _fail('correspondence', 'discarded payload unexpectedly binds a value')
                            else:
                                declared = declare(token)
                                if binding is not declared:
                                    _fail('correspondence', 'arm payload is not its authored Binding')
                                inner[token.text] = declared
                        block(a.children, b.children, inner)
                elif right.children:
                    _fail('correspondence', 'plain loop control has generated children')

        if authored.body is not None:
            block(authored.body, function.body, visible)
        if len(local_bindings) != len(function.bindings):
            _fail('correspondence', 'plain function contains unaccounted checked Bindings')
        binding_sites.extend(local_bindings)
        statement_sites.extend(local_statements)
    return AuthoredIndex(source_name, function_sites, binding_sites, statement_sites, checked)


def index_scope_origins(source, checked, *, source_name):
    """Separate internal opt-in consumer; ordinary index_authored stays unchanged."""
    from .scope_origins import index_scope_origins as consume
    return consume(source, checked, source_name=source_name)
