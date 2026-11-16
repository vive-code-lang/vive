"""Bounded lexical modules with closed values and private provider bindings."""
from dataclasses import dataclass, field, replace
import errno
import os
from pathlib import Path
import stat

from .model import HostType, Node, OutcomeType, RecordType, ResultType, SumType, Token, fail
from .parser import Parser
from .checking import Checked
from .profiles import DEFAULT_SOURCE_PROFILE, SourceProfile
from .pattern_bindings import nodes as syntax_nodes

MAX_MODULES = 32
MAX_DEPTH = 16
MAX_BYTES = 256 * 1024
MAX_FORWARD_WORK = 8192


def _read_source(path):
    # Check the opened object: a separate path preflight can race replacement.
    # NONBLOCK avoids waiting for a local FIFO writer; regular filesystem IO
    # and name resolution still have no hard deadline here.
    flags = os.O_RDONLY | getattr(os, 'O_CLOEXEC', 0) | getattr(os, 'O_NONBLOCK', 0)
    fd = os.open(path, flags)
    with os.fdopen(fd, 'rb') as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise OSError(errno.EINVAL, 'module source must be a regular file')
        return stream.read(65537)


class ModuleLibrary:
    """Keep lexical Surface names separate from checked provider identities."""
    experimental_byte_views = False

    @property
    def provider(self):
        return self.library.provider

    def __init__(self, library, bindings, resources):
        self.library, self.bindings, self.resources = library, bindings, resources
        self.names, self.import_path = library.names, library.import_path
        self.experimental_word_outcomes = library.experimental_word_outcomes

    def bind(self, name, parameters, singletons):
        return self.library.bind(self.bindings[name], parameters, singletons)

    def variant_call(self, name, parameters, outcome, resources, owner_inputs=()):
        plan = self.library.variant_call(self.bindings[name], parameters, outcome, resources, owner_inputs)
        if plan is not None and plan.consumed_inputs:
            raise ValueError('a consuming variant provider requires a standalone Source module')
        return plan

    def bind_outcome(self, name, parameters, success_count, error_count):
        return self.library.bind_outcome(self.bindings[name], parameters, success_count, error_count)

    def bind_byte_outcome(self, name, parameters, readonly_input, success_count, error_count):
        return self.library.bind_byte_outcome(self.bindings[name], parameters, readonly_input,
                                               success_count, error_count)

    def bind_mutable_byte_outcome(self, name, parameters, mutable_input, success_count, error_count):
        return self.library.bind_mutable_byte_outcome(self.bindings[name], parameters, mutable_input,
                                                       success_count, error_count)


    def bind_word_span_outcome(self, name, parameters, readonly_input, success_count, error_count):
        return self.library.bind_word_span_outcome(self.bindings[name], parameters, readonly_input,
                                                  success_count, error_count)

    def bind_host_outcome(self, name, parameters, host_inputs, success_count, error_count):
        return self.library.bind_host_outcome(self.bindings[name], parameters, host_inputs,
                                             success_count, error_count)

    def bind_owner(self, name, parameters, nominal, mode, owner, singletons):
        plan = self.library.bind_owner(self.bindings[name], parameters,
                                       self.resources[nominal], mode, owner, singletons)
        return replace(plan, nominal=nominal)

    def bind_transition(self, *args):
        raise ValueError('imported owner transitions require a separate module profile')


@dataclass
class Module:
    path: Path
    text: str
    parser: Parser
    name: str
    domains: dict
    functions: dict
    imports: dict


@dataclass
class Linked:
    module: str
    domains: dict
    functions: dict
    sums: dict
    resources: dict
    sum_tokens: dict
    count_authority: tuple = ()
    records: dict = field(default_factory=dict)
    declaration_tokens: dict = field(default_factory=dict)

    def parse(self):
        return self.module, self.domains, self.functions


class Graph:
    def __init__(self, entry, source=None, *, experimental_nested=False, experimental_lexical=False,
                 experimental_failure_scopes=False, experimental_module_failure_scopes=False,
                 source_profile=DEFAULT_SOURCE_PROFILE, trace_authored_origins=False):
        if type(trace_authored_origins) is not bool:
            raise ValueError('trace_authored_origins requires an actual bool')
        self.trace_authored_origins = trace_authored_origins
        self.requested_entry = Path(entry).absolute()
        self.entry = self.requested_entry.resolve()
        self.root = self.entry.parent
        self.override = source
        self.source_profile = source_profile
        self.experimental_nested = experimental_nested
        self.experimental_lexical = experimental_lexical
        self.experimental_failure_scopes = experimental_failure_scopes
        self.experimental_module_failure_scopes = experimental_module_failure_scopes
        self.modules, self.names, self.files = {}, {}, {}
        self.active, self.total = set(), 0

    def read(self, path, token, expected=None, depth=0):
        logical = Path(path)
        actual = logical.resolve()
        if not actual.is_relative_to(self.root):
            fail('S_IMPORT', 'module path escapes the entry directory', token)
        if actual in self.active:
            fail('S_IMPORT', 'cyclic module imports are not supported', token)
        if actual in self.modules:
            module = self.modules[actual]
            if expected is not None and module.name != expected:
                fail('S_IMPORT', 'import path and declared module name disagree', token)
            return module
        if depth > MAX_DEPTH or len(self.modules) >= MAX_MODULES:
            fail('S_LIMIT', 'module graph budget exceeded', token)
        try:
            data = _read_source(actual)
            text = data.decode('utf-8')
        except OSError as error:
            fail('S_IMPORT', f'cannot read module {logical.relative_to(self.root)}: {error.strerror}', token)
        except UnicodeError:
            fail('S_IMPORT', 'module source must be UTF-8', token)
        self.files[logical] = (actual, data)
        if actual == self.entry and self.override is not None:
            text = self.override
        self.total += len(text.encode('utf-8'))
        if len(data) > 65536 or self.total > MAX_BYTES:
            fail('S_LIMIT', 'module source budget exceeded', token)
        from .failure_scopes import _Parser as parser_type
        parser = parser_type(text, allow_imports=True, source_name=logical.relative_to(self.root).as_posix(),
                        experimental_nested=self.experimental_nested, experimental_lexical=self.experimental_lexical,
                        experimental_byte_views=self.source_profile is SourceProfile.READONLY_BYTES)
        name, domains, functions = parser.parse()
        if expected is not None and name != expected:
            fail('S_IMPORT', 'import path and declared module name disagree', token)
        if name in self.names:
            fail('S_IMPORT', 'one module identity cannot name two source files', token)
        module = Module(actual, text, parser, name, domains, functions, {})
        self.modules[actual] = module
        self.names[name] = module
        self.active.add(actual)
        for path_token, alias in parser.imports:
            if alias.text in module.imports:
                fail('S_IMPORT', 'duplicate import qualifier', alias)
            dependency = self.root.joinpath(*path_token.text.split('.')).with_suffix('.vive')
            module.imports[alias.text] = self.read(dependency, path_token, path_token.text, depth + 1)
        self.active.remove(actual)
        return module

    def unchanged(self):
        for logical, (actual, data) in self.files.items():
            try:
                # The root is indexed by its canonical path for imports and source labels.
                requested = self.requested_entry if logical == self.entry else logical
                if requested.resolve(strict=True) != actual:
                    return False
                current = _read_source(actual)
                if current != data:
                    return False
            except (OSError, RuntimeError):
                return False
        return True

    def check(self, entry, library=None):
        checked = self._check(entry, library)
        if self.trace_authored_origins and not hasattr(checked, '_scope_origin_ledger'):
            from .scope_origins import Unavailable
            checked._scope_origin_ledger = Unavailable('profile')
        return checked

    def _check(self, entry, library=None):
        def record_outcome(module, kind):
            if isinstance(kind, str):
                if '.' in kind:
                    alias, name = kind.split('.', 1)
                    if alias in module.imports:
                        return record_outcome(module.imports[alias], name)
                kind = module.parser.sums.get(kind, kind)
            if not isinstance(kind, OutcomeType):
                return False
            for _, fields in kind.variants():
                for field in fields:
                    if isinstance(field, str) and field in module.parser.records:
                        return True
                    if isinstance(field, str) and '.' in field:
                        alias, name = field.split('.', 1)
                        if alias in module.imports and name in module.imports[alias].parser.records:
                            return True
            return False
        for module in self.modules.values():
            for name, fn in module.functions.items():
                if fn.body is None and any(
                        record_outcome(module, kind) for kind in (*fn.annotations.values(), fn.result)):
                    fail('S_UNSUPPORTED', 'record-bearing outcomes require Source helper bodies', fn.token)
        from .count_iteration import parsed_group, preflight as preflight_counts
        groups = tuple(parsed_group(module.functions, module.domains, module.parser, module=module.name,
                            aliases=tuple((alias, child.name) for alias, child in module.imports.items()))
                          for module in self.modules.values())
        from .word_forwarding import preflight_word_forwarding
        preflight_word_forwarding(groups)
        from .readonly_views import preflight_word_windows
        preflight_word_windows(groups)
        from .byte_calls import preflight as preflight_bytes
        preflight_bytes(((module.functions, module.parser, module.domains)
                         for module in self.modules.values()), self.source_profile, groups=groups)
        count_resources = preflight_counts(groups, self.source_profile)
        from .projection_catalog import expand as expand_projections
        for module in self.modules.values():
            expand_projections(module.parser, module.functions, library)
        from .host_views import preflight
        preflight(((module.functions, module.parser.sums, module.parser.resources,
                    set(module.domains) | set(module.parser.sums) | set(module.parser.resources) | set(module.parser.records))
                   for module in self.modules.values()), self.source_profile)
        # A cached dependency still contributes its full depth to every importer.
        # Checking only recursive read calls makes the bound depend on import order.
        depths = {}
        def depth(module):
            if module.path not in depths:
                depths[module.path] = max((1 + depth(child) for child in module.imports.values()), default=0)
            return depths[module.path]
        if depth(entry) > MAX_DEPTH:
            fail('S_LIMIT', 'module graph depth budget exceeded', entry.parser.token)
        from .operation_forwarding import OperationForwardings, selects_provider
        from .operation_body_units import OperationBodies, has_bodies
        from .operation_lexical_units import LexicalBodies, has_lexical
        from .failure_scopes import probe, walk
        markers = [(module, node) for module in self.modules.values()
                   for fn in module.functions.values() for node in walk(fn.body)
                   if node.kind == 'failure_scope']
        if markers:
            module, marker = markers[0]
            modular = len(self.modules) != 1 or module is not entry or bool(entry.parser.imports)
            marked_loops = [node for m in self.modules.values() for fn in m.functions.values()
                if any(n.kind == 'failure_scope' for n in walk(fn.body))
                for node in walk(fn.body) if node.kind in ('while', 'for')]
            public_owner = any(not m.parser.public.isdisjoint(m.parser.resources) for m in self.modules.values())
            if public_owner:
                fail('S_SCOPE', 'failure scopes require private resource bindings throughout the module graph', marker.token)
            if any(selects_provider(m) or has_bodies(m) or has_lexical(m) for m in self.modules.values()):
                fail('S_SCOPE', 'failure scopes cannot mix with private operation units', marker.token)
            if modular and marked_loops:
                fail('S_SCOPE', 'marked loops currently require a standalone private resource module', marked_loops[0].token)
            if not modular:
                normal_loops = bool(marked_loops) and not (self.experimental_failure_scopes or self.experimental_module_failure_scopes)
                checked = probe(entry.text, library, source_name=entry.path.name,
                    experimental_loops=normal_loops, terminal_sharing=normal_loops,
                    source_profile=self.source_profile if count_resources else SourceProfile.CONTROL,
                    trace_authored_origins=self.trace_authored_origins)
                checked.failure_scope_report.update(experimental=self.experimental_failure_scopes,
                    public_admission=not self.experimental_failure_scopes)
                if normal_loops:
                    checked.failure_scope_report['loop_profile']='standalone-private-one-marked-owner-v1'
                    checked.failure_scope_report['terminal_sharing']['experimental']=False
                if not self.unchanged():
                    fail('S_STALE', 'source changed during checking', entry.parser.token)
                return checked
        for module in self.modules.values():
            if module is not entry and (selects_provider(module) or has_bodies(module) or has_lexical(module)):
                fail('S_OPERATION', 'private Core operation units cannot be imported', module.parser.token)
        if has_lexical(entry):
            checked = LexicalBodies(entry, library, experimental=self.experimental_lexical)
            if not self.unchanged():
                fail('S_STALE', 'source changed during checking', entry.parser.token)
            return checked
        if has_bodies(entry):
            # Explicit imports, including an alias named core, never activate
            # provider-body admission or cause the attached body to be ignored.
            checked = OperationBodies(entry, library, experimental_nested=self.experimental_nested)
            if not self.unchanged():
                fail('S_STALE', 'source changed during checking', entry.parser.token)
            return checked
        if selects_provider(entry):
            checked = OperationForwardings(entry, library)
            if not self.unchanged():
                fail('S_STALE', 'source changed during checking', entry.parser.token)
            return checked
        if not entry.parser.imports and entry.parser.public.isdisjoint(
                entry.parser.resources.keys() | entry.parser.records.keys()):
            for fn in entry.functions.values():
                if fn.forwarding is not None:
                    fail('S_FORWARD', 'forwarding requires an imported public function', fn.token)
            checked = Checked(entry.text, library=library, source_profile=self.source_profile)
            if not self.unchanged():
                fail('S_STALE', 'source changed during checking', entry.parser.token)
            return checked
        return self.link(entry, library)

    def sources(self):
        return {m.path.relative_to(self.root).as_posix(): m.text for m in self.modules.values()}

    def source_files(self):
        """Materialize captured contents under names the imports actually use.

        Canonical paths still identify checked origins and edit revisions. A
        source reply instead needs logical filenames so an in-root symlink can
        be reconstructed as an ordinary file without breaking the import.
        """
        return {logical.relative_to(self.root).as_posix(): self.modules[actual].text
                for logical, (actual, _) in self.files.items()}

    def link(self, entry, library=None):
        domains, functions, origins, visibility, visible = {}, {}, {}, {}, set()
        sums, sum_tokens, records, record_tokens = {}, {}, {}, {}
        resources, core_resources, bindings = {}, {}, {}
        forwarding = [fn for module in self.modules.values() for fn in module.functions.values()
                      if fn.forwarding is not None]
        if forwarding and library is None and any(module.parser.resources or any(
                fn.body is None and fn.forwarding is None for fn in module.functions.values())
                for module in self.modules.values()):
            fail('S_UNSUPPORTED', 'forwarding resource modules require an explicit checked Core library', forwarding[0].token)
        constructors = {'Ok', 'Err'}
        for module in self.modules.values():
            if library is None and (module.parser.resources or any(
                    fn.body is None and fn.forwarding is None for fn in module.functions.values())):
                fail('S_LIBRARY', 'resource modules require an explicit checked Core library',
                     next(iter(module.parser.declaration_tokens.values())))
            for name, finalizer in module.parser.resources.items():
                if finalizer is None:
                    fail('S_OPERATION', 'pending duties currently require a single private source module',
                         module.parser.declaration_tokens[name])
                canonical = module.name + '.' + name
                core_resources[canonical] = name
                if name in module.parser.public:
                    finish = module.functions.get(finalizer.text)
                    if finish is None or finish.core_target is None:
                        fail('S_RESOURCE', f'public resource {canonical} requires an explicit checked finalizer', finalizer)
                    visible.add(canonical)
            for name, bounds in module.domains.items():
                canonical = module.name + '.' + name
                domains[canonical] = bounds
                if name in module.parser.public:
                    visible.add(canonical)
            for name, outcome in module.parser.sums.items():
                canonical = module.name + '.' + name
                sum_tokens[canonical] = module.parser.sum_tokens[name]
                constructors.update(tag for tag, _ in outcome.variants())
                if name in module.parser.public:
                    visible.add(canonical)
            for name in module.parser.records:
                if name in module.parser.public:
                    visible.add(module.name + '.' + name)
        if not entry.functions:
            fail('S_ENTRY', 'entry module has no function', entry.parser.token)

        def member(module, spelling, token, category):
            target, name = module, spelling
            if '.' in spelling:
                parts = spelling.split('.')
                if len(parts) != 2 or parts[0] not in module.imports:
                    fail('S_IMPORT', 'qualified name requires an imported qualifier and member', token)
                target, name = module.imports[parts[0]], parts[1]
                if name not in target.parser.public:
                    fail('S_VISIBILITY', 'imported member is private or unavailable', token)
            table = ({**target.domains, **target.parser.sums, **target.parser.resources, **target.parser.records} if category == 'type'
                     else target.domains if category == 'domain' else target.parser.records if category == 'record'
                     else target.functions)
            if name not in table:
                fail('S_TYPE' if category in ('domain', 'type') else 'S_NAME', f'unknown {category} {spelling}', token)
            return (name if category == 'function' and target is entry else target.name + '.' + name)

        def kind(module, value, token):
            if isinstance(value, HostType):
                return value
            if value is None or value == 'Bool':
                return value
            if (value in ('Bytes', 'Words') and self.source_profile is SourceProfile.READONLY_BYTES and
                    value not in module.domains and value not in module.parser.sums and
                    value not in module.parser.resources and value not in module.parser.records):
                return value
            if isinstance(value, ResultType):
                return ResultType(kind(module, value.ok, token), kind(module, value.err, token))
            return member(module, value, token, 'type')

        for module in self.modules.values():
            for name, record in module.parser.records.items():
                canonical = module.name + '.' + name
                token = module.parser.declaration_tokens[name]
                record_tokens[canonical] = token
                records[canonical] = RecordType(canonical, tuple(
                    (field, kind(module, field_type, token)) for field, field_type in record.fields))

        for module in self.modules.values():
            for name, outcome in module.parser.sums.items():
                canonical = module.name + '.' + name
                variants = tuple((tag, tuple(kind(module, field, sum_tokens[canonical]) for field in fields))
                                 for tag, fields in outcome.variants())
                sums[canonical] = SumType(canonical, variants)
        for name, outcome in sums.items():
            for _, fields in outcome.variants():
                if any(isinstance(field, OutcomeType) or field in sums or field in core_resources for field in fields):
                    fail('S_UNSUPPORTED', 'named module outcomes require scalar payloads', sum_tokens[name])

        for module in self.modules.values():
            for name, finalizer in module.parser.resources.items():
                resources[module.name + '.' + name] = replace(finalizer,
                    text=member(module, finalizer.text, finalizer, 'function'))

        def closed(value, token):
            if value in sums:
                if value not in visible:
                    fail('S_VISIBILITY', 'public module signatures require public outcome contracts', token)
                fields = tuple(field for _, fields in sums[value].variants() for field in fields)
            else:
                fields = (value.ok, value.err) if isinstance(value, ResultType) else (value,)
            for field in fields:
                if field in resources and field not in visible:
                    fail('S_VISIBILITY', f'public module signature exposes private resource {field}', token)
            if any(not isinstance(field, HostType) and field != 'Bool' and not (field in ('Bytes', 'Words') and self.source_profile is SourceProfile.READONLY_BYTES)
                   and field not in visible for field in fields):
                fail('S_VISIBILITY', 'public module signatures require public domain contracts', token)

        for name in sums:
            if name in visible:
                closed(name, sum_tokens[name])

        def walk(module, value, fn):
            for value in syntax_nodes(value):
                if value.kind == 'bind' and value.value is not None:
                    value.value = kind(module, value.value, value.token)
                elif value.kind == 'call':
                    spelling = value.value
                    target, name = module, spelling
                    if spelling in constructors:
                        value.constructor = spelling
                        if spelling not in module.domains and spelling not in module.functions and spelling not in module.parser.records:
                            # This remains a possible contextual constructor, but
                            # must never capture a same-spelled root declaration.
                            value.value = module.name + '.' + spelling
                            continue
                    if '.' in spelling:
                        parts = spelling.split('.')
                        if len(parts) != 2 or parts[0] not in module.imports:
                            fail('S_IMPORT', 'unknown import qualifier', value.token)
                        target, name = module.imports[parts[0]], parts[1]
                    category = 'domain' if name in target.domains else 'record' if name in target.parser.records else 'function'
                    value.value = member(module, spelling, value.token, category)
                elif value.kind == 'name' and '.' in value.value:
                    parts = value.value.split('.')
                    view_length = (self.source_profile is SourceProfile.READONLY_BYTES and
                        len(parts) == 2 and parts[1] == 'len' and
                        fn.annotations.get(parts[0]) in ('Bytes', 'Words') and
                        fn.modes.get(parts[0]) in ('view', 'edit'))
                    if (records or view_length or any(isinstance(kind, HostType) for fn in module.functions.values()
                                       for kind in fn.annotations.values())) and parts[0] not in module.imports:
                        # An importer need not declare a record to project a
                        # local value. Preserve ordinary import-qualified names
                        # and calls; the type checker decides whether this local
                        # actually has the requested scalar record field.
                        token = value.token
                        projected = Node('name', replace(token, text=parts[0]), value=parts[0])
                        offset = len(parts[0])
                        for field_name in parts[1:]:
                            field_token = replace(token, text=field_name, column=token.column + offset + 1)
                            projected = Node('field', field_token, value=field_name, children=[projected])
                            offset += len(field_name) + 1
                        value.kind, value.token, value.value, value.children = (
                            projected.kind, projected.token, projected.value, projected.children)
                    else:
                        fail('S_UNSUPPORTED', 'imported members are types or direct calls in this profile', value.token)

        def contains_record(kind):
            kind = sums.get(kind, kind) if isinstance(kind, str) else kind
            return (isinstance(kind, str) and kind in records) or (
                isinstance(kind, OutcomeType) and any(
                    field in records for _, fields in kind.variants() for field in fields))

        def copyable_boundary(kind):
            kind = sums.get(kind, kind) if isinstance(kind, str) else kind
            def leaf(field):
                return isinstance(field, str) and (field == 'Bool' or
                                                   field in domains or field in records)
            if isinstance(kind, OutcomeType):
                return all(leaf(field) for _, fields in kind.variants() for field in fields)
            return leaf(kind)

        pending = {}
        for module in self.modules.values():
            for name, fn in module.functions.items():
                public = name in module.parser.public
                canonical = member(module, name, fn.token, 'function')
                origins[canonical] = module.path.relative_to(self.root).as_posix()
                visibility[canonical] = public
                if fn.forwarding is not None:
                    fn.name, fn.public = canonical, public and module is entry
                    pending[canonical] = module, fn
                    continue
                fn.result = kind(module, fn.result, fn.token)
                outcome = sums.get(fn.result, fn.result)
                if isinstance(outcome, OutcomeType) and outcome.payloads(name) is not None:
                    fail('S_DUPLICATE', 'function name also names its result alternative', fn.token)
                annotations = {n: kind(module, v, fn.token) for n, v in fn.annotations.items()}
                signature = list(annotations.values())
                if isinstance(fn.result, ResultType):
                    signature.extend((fn.result.ok, fn.result.err))
                owners = [ty for ty in signature if ty in resources]
                if fn.body is None:
                    for ty in owners:
                        declaring_module = ty.rpartition('.')[0]
                        if declaring_module != module.name:
                            fail('S_VISIBILITY', f'only {declaring_module} may bind Core operations for {ty}', fn.token)
                    if public and not (owners and fn.core_target is not None):
                        fail('S_LIBRARY', 'Core binding prototypes must remain private to their Surface module', fn.token)
                params = []
                for param, token in fn.params:
                    annotation = annotations.get(param.text)
                    if public:
                        if annotation in resources and annotation not in visible:
                            fail('S_UNSUPPORTED', f'public input exposes private resource {annotation}', param)
                        closed(annotation, param)
                    params.append((param, replace(token, text=str(annotation)) if token else None))
                if public:
                    closed(fn.result, fn.token)
                fn.params, fn.annotations = params, annotations
                walk(module, fn.body, fn)
                fn.name = member(module, name, fn.token, 'function')
                if fn.body is None:
                    bindings[fn.name] = name
                fn.source_exported = public
                local_export = public and module is entry
                signature = (*annotations.values(), fn.result)
                native_copyable = (local_export and fn.body is not None and
                                   all(copyable_boundary(ty) for ty in signature))
                source_only = bool(owners) or (any(contains_record(ty) for ty in signature) and
                                               not native_copyable)
                fn.public = local_export and not source_only
                fn.module_only = local_export and source_only
                functions[fn.name] = fn

        active, work = set(), 0

        def resolve(name):
            nonlocal work
            if name in functions:
                return functions[name]
            module, fn = pending[name]
            if name in active:
                fail('S_FORWARD', 'cyclic forwarding declarations are unsupported', fn.token)
            active.add(name)
            declaration = fn.forwarding
            target_name = member(module, declaration.target.text, declaration.target, 'function')
            target = resolve(target_name)
            word_roots = [param for param, kind in target.annotations.items() if kind == 'Words']
            if word_roots and (target.body is None or target.forwarding is not None or
                               getattr(target, 'lexical', None) is not None):
                fail('S_FORWARD', 'Words forwarding requires a direct defined Source target', declaration.target)
            mutable_bytes = any(function.annotations.get(param.text) == 'Bytes' and
                                function.modes.get(param.text) == 'edit'
                                for function in functions.values() for param, _ in function.params)
            if mutable_bytes and not any(kind == 'Bytes' for kind in target.annotations.values()):
                fail('S_VIEW', 'mutable byte forwarding requires a byte target', declaration.target)
            bound = {formal.text:value for formal,value in declaration.bindings}
            names = {formal.text for formal,_ in target.params}
            for formal,_ in declaration.bindings:
                if formal.text not in names:
                    fail('S_FORWARD', 'unknown forwarding formal', formal)
            work += 2 * len(target.params) - len(bound)
            if work > MAX_FORWARD_WORK:
                fail('S_LIMIT', 'forwarding elaboration budget exceeded', fn.token)
            fn.result = target.result
            outcome = sums.get(fn.result, fn.result)
            if isinstance(outcome, OutcomeType) and outcome.payloads(fn.token.text) is not None:
                fail('S_DUPLICATE', 'function name also names its result alternative', fn.token)
            args = []
            for formal,_ in target.params:
                if formal.text in bound:
                    kind = target.annotations[formal.text]
                    if kind in ('Bytes', 'Words') or isinstance(kind, OutcomeType) or kind in sums:
                        fail('S_FORWARD', 'forwarding literals require scalar parameter contracts', bound[formal.text].token)
                    args.append(bound[formal.text])
                else:
                    token = replace(fn.token, text=formal.text)
                    kind = target.annotations[formal.text]
                    fn.params.append((token, replace(token, text=str(kind))))
                    fn.annotations[formal.text] = kind
                    if kind == 'Words':
                        if (self.source_profile is not SourceProfile.READONLY_BYTES or
                                target.modes.get(formal.text) != 'view'):
                            fail('S_VIEW', 'Words forwarding requires an exact readonly access contract', token)
                        fn.modes[formal.text] = 'view'
                    if kind == 'Bytes':
                        mode = target.modes.get(formal.text)
                        if (self.source_profile is not SourceProfile.READONLY_BYTES or
                                mode not in ('view', 'edit') or (not mutable_bytes and not any(
                                    node.kind == 'for' for function in functions.values()
                                    for node in syntax_nodes(function.body)))):
                            fail('S_VIEW', 'byte forwarding requires a checked byte-library access contract', token)
                        fn.modes[formal.text] = mode
                    args.append(Node('name', token, value=formal.text))
            fn.body = [Node('return', fn.token, children=[
                Node('call', declaration.target, value=target_name, children=args)])]
            functions[name] = fn
            active.remove(name)
            return fn

        for name in pending:
            resolve(name)
        from .count_iteration import ModulePartition
        authority = []
        for module in self.modules.values():
            function_names = {name: fn.name for name, fn in module.functions.items()}
            type_names = {name: module.name + '.' + name for name in
                          (*module.domains, *module.parser.sums, *module.parser.resources, *module.parser.records)}
            authority.append(ModulePartition(module.name, frozenset(function_names.values()),
                frozenset(type_names[name] for name in module.domains),
                frozenset(type_names[name] for name in module.parser.sums),
                frozenset(type_names[name] for name in module.parser.resources),
                frozenset({**type_names, **function_names}[name] for name in module.parser.public),
                tuple((alias, child.name) for alias, child in module.imports.items()),
                tuple(module.parser.core_projection_groups),
                frozenset(type_names[name] for name in module.parser.records)))
        parsed = Linked(entry.name, domains, functions, sums, resources, sum_tokens, tuple(authority),
                        records=records, declaration_tokens=record_tokens)
        provider = ModuleLibrary(library, bindings, core_resources) if library is not None else None
        from .failure_scopes import check_parsed, walk
        if any(n.kind == 'failure_scope' for f in functions.values() for n in walk(f.body)):
            checked = check_parsed(entry.text, provider, parsed,
                tokens=(token for module in self.modules.values() for token in module.parser.tokens),
                root_functions={name for name, source in origins.items() if source == entry.path.name})
            checked.failure_scope_report.update(module_scope=True,
                experimental=self.experimental_module_failure_scopes,
                public_admission=not self.experimental_module_failure_scopes)
        else:
            checked = Checked(entry.text, parsed=parsed, library=provider, source_profile=self.source_profile)
        checked.resource_core_names = {**core_resources, **checked.resource_core_names}
        checked.module_sources = self.sources()
        checked.function_sources = origins
        checked.module_public = visibility
        checked.module_graph = self
        used = {entry.name + '.' + name for name in entry.domains if name in entry.parser.public}
        public_sums = {entry.name + '.' + name for name in entry.parser.sums if name in entry.parser.public}
        public_records = {entry.name + '.' + name for name in entry.parser.records if name in entry.parser.public}
        for fn in checked.functions.values():
            if fn.public or fn.module_only:
                for kind in [fn.result, *(kind.root().name for kind in fn.parameter_types)]:
                    if isinstance(kind, RecordType):
                        public_records.add(kind.name)
                    elif isinstance(kind, OutcomeType):
                        used.update(field for _, fields in kind.variants() for field in fields)
                        if isinstance(kind, SumType):
                            public_sums.add(kind.name)
                    else:
                        used.add(kind)
        for name in public_sums:
            used.update(field for _, fields in sums[name].variants() for field in fields)
        checked.api_domain_names = used
        checked.api_resource_names = {entry.name + '.' + name for name in entry.parser.resources
                                      if name in entry.parser.public} | (used & resources.keys())
        checked.api_sum_names = public_sums
        checked.api_record_names = public_records
        if not self.unchanged():
            fail('S_STALE', 'module source changed during checking', entry.parser.token)
        return checked


def load(path, library=None, *, source=None, experimental_nested=False, experimental_lexical=False,
         experimental_failure_scopes=False, experimental_module_failure_scopes=False,
         source_profile=DEFAULT_SOURCE_PROFILE, trace_authored_origins=False):
    graph = Graph(path, source, experimental_nested=experimental_nested, experimental_lexical=experimental_lexical,
                  experimental_failure_scopes=experimental_failure_scopes,
                  experimental_module_failure_scopes=experimental_module_failure_scopes,
                  source_profile=source_profile, trace_authored_origins=trace_authored_origins)
    entry = graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
    return graph.check(entry, library)
