"""Resolve and check Surface declarations, local types, calls and ownership."""
from dataclasses import replace
import hashlib
import json

from .model import (Binding, HostCaptureType, HostType, MAX_NUMERIC, MutableBytesType, OutcomeType, PROFILE, ResultType,
                    RecordType, SumType, Token, Type, fail, unify)
from .core_calls import OwnerCall
from .parser import Parser
from .profiles import SourceProfile
from .readonly_views import (is_byte_type, is_word_span_type, is_readonly_type,
                             prepare_word_spans, word_span_argument, is_mutable_byte_type)


class Checked:
    def prepare_core_instances(self):
        from .core_instances import select
        # ModuleLibrary wraps the same checked provider with lexical names.
        provider = self.library.provider if self.library is not None else None
        for fn in self.functions.values():
            if fn.core_target is None:
                continue
            target = fn.core_target
            if provider is None or fn.public or fn.body is not None:
                fail('S_LIBRARY', 'explicit Core targets require a private prototype and checked provider', target.token)
            try:
                self.core_instances[fn.name] = select(provider, target.token.text, target.arguments)
            except ValueError as error:
                fail('S_LIBRARY', str(error), target.token)
        # A finalizer determines physical representation, never logical identity.
        # Do this before binding operations so declaration order is irrelevant.
        for nominal, finalizer in self.resources.items():
            if finalizer is None:
                continue
            instance = self.core_instances.get(finalizer.text)
            if instance is None:
                continue
            try:
                ty, spelling = instance.terminal_type()
            except ValueError as error:
                fail('S_LIBRARY', str(error), finalizer)
            self.resource_core_types[nominal] = ty
            self.resource_core_names[nominal] = spelling

    def __init__(self, source, library=None, *, parsed=None, source_profile=SourceProfile.CONTROL,
                 single_owner_functions=()):
        self._prepare(source, library, parsed=parsed, source_profile=source_profile)
        from .ownership import _single_owner_selection
        self.single_owner_functions = _single_owner_selection(self, single_owner_functions)
        self._validate_ownership()

    def _initialize_module(self, source, library, module, domains, functions, sums, resources,
                           source_profile=SourceProfile.CONTROL):
        self._ownership_validated = False
        self.source, self.library, self.module = source, library, module
        self.domains, self.functions = domains, functions
        self.sums, self.resources = sums, resources
        self.records = {}
        self.owned_records = {}
        self.owned_results = {}
        self._owned_result_kinds = set()
        self._owned_result_consumers = set()
        self._owned_record_schemas = {}
        self.public_record_names = set()
        self.public_sum_names = set()
        self.source_profile = source_profile
        self.count_resource_profile = False
        self.count_resource_owner_limit = 1
        self.single_owner_functions = ()
        self.externals, self.api_resource_names = {}, set()
        self.host_schemas = []
        self.resource_core_names = dict(library.resources) if library is not None else {}

    def _prepare(self, source, library=None, *, parsed=None, source_profile=SourceProfile.CONTROL):
        """Private typed phase; only a fully validated Checked may be emitted."""
        if not isinstance(source_profile, SourceProfile):
            raise ValueError('source_profile requires a SourceProfile selection')
        parser = parsed if parsed is not None else Parser(source,
            experimental_byte_views=source_profile is SourceProfile.READONLY_BYTES or
                                    (library is not None and library.experimental_byte_views))
        module, domains, functions = parser.parse()
        self.package_calls = getattr(parser, 'package_calls', {})
        from .count_iteration import groups_for_parser, preflight as preflight_counts
        # A new consuming body needs original source visibility even after the
        # linker has hidden module-only/public owner signatures from host APIs.
        taking = [fn for fn in functions.values() if fn.body is not None and any(
            fn.modes.get(name) == 'take' and isinstance(kind, str) and kind in parser.resources and
            parser.resources[kind] is not None for name, kind in fn.annotations.items())]
        records = getattr(parser, 'records', {})
        record_token = (next(iter(functions.values())).token if records and functions else None)
        mutable_token = next((param for fn in functions.values() for param, _ in fn.params
            if fn.annotations.get(param.text) == 'Bytes' and fn.modes.get(param.text) == 'edit' and
            'Bytes' not in (set(domains) | set(parser.sums) | set(parser.resources) | set(records))), None)
        from .pattern_bindings import nodes
        word_window_token = next((node.token for fn in functions.values()
            if 'Words' in fn.annotations.values() for node in nodes(fn.body)
            if node.kind == 'byte_window'), None)
        word_forward_token = next((fn.token for fn in functions.values()
            if fn.forwarding is not None and 'Words' in fn.annotations.values()), None)
        groups = groups_for_parser(module, domains, functions, parser,
            required_token=taking[0].token if taking else record_token or mutable_token or word_window_token or word_forward_token)
        if taking:
            for group in groups:
                if group.public is None:
                    fail('S_RESOURCE', 'consuming helpers require complete parsed visibility', taking[0].token)
        from .byte_calls import preflight as preflight_bytes
        preflight_bytes(((functions, parser, domains),), source_profile, groups=groups)
        count_resources = preflight_counts(groups, source_profile)
        from .projection_catalog import expand as expand_projections
        expand_projections(parser, functions, library)
        self._initialize_module(source, library, module, domains, functions, parser.sums,
                                parser.resources, source_profile)
        self.count_resource_profile = bool(count_resources)
        if count_resources:
            from .count_iteration import ordinary_owner_limit
            self.count_resource_owner_limit = ordinary_owner_limit(groups)
            if getattr(parser, '_count_single_owner', False) is True:
                self.count_resource_owner_limit = 1
        self.records = dict(getattr(parser, 'records', {}))
        public_names = {name for group in groups for name in (group.public or ())}
        from .owned_records import separate, describe
        self.records, owned_schemas = separate(self, self.records,
            getattr(parser, 'declaration_tokens', {}), record_token, public_names)
        self._owned_record_schemas = owned_schemas
        if owned_schemas:
            tokens = getattr(parser, 'tokens', ())
            marker = next((token for index, token in enumerate(tokens[:-3])
                           if token.text == 'using' and tokens[index + 1].text in ('keep', 'replace')
                           and tokens[index + 3].text == ':='), None)
            if marker is not None:
                fail('S_SCOPE', 'owned products and failure scopes require a separate profile', marker)
        from .owned_result_checking import signatures as result_signatures, consumer_signatures
        self._owned_result_kinds = result_signatures(self, owned_schemas)
        consumer_kinds, self._owned_result_consumers = consumer_signatures(self, owned_schemas)
        self._owned_result_kinds.update(consumer_kinds)
        from .owned_checking import signatures
        signatures(self, owned_schemas)
        self.prepare_records(getattr(parser, 'declaration_tokens', {}), record_token)
        self.public_record_names = self.records.keys() & public_names
        for name in self.public_record_names:
            record = self.records[name]
            for _, kind in record.fields:
                if kind != 'Bool' and kind not in public_names:
                    token = getattr(parser, 'declaration_tokens', {}).get(name, record_token)
                    fail('S_VISIBILITY', 'public record fields must expose public type contracts', token)
        # Public Source contracts do not authorize legacy Core/native transport.
        for fn in self.functions.values():
            if fn.body is None and fn.name not in self.package_calls and any(
                    self.record_outcome(kind) for kind in (*fn.annotations.values(), fn.result)):
                fail('S_UNSUPPORTED', 'record-bearing outcomes require Source helper bodies', fn.token)
        self.sums = {name: self.normalize_outcome(kind, parser.sum_tokens[name])
                     for name, kind in self.sums.items()}
        self.public_sum_names = self.sums.keys() & public_names
        def public_outcome(kind, token):
            kind = self.sums.get(kind, kind) if isinstance(kind, str) else kind
            if not self.record_outcome(kind):
                return
            if isinstance(kind, SumType) and kind.name not in self.public_sum_names:
                fail('S_VISIBILITY', 'public signatures require a public outcome contract', token)
            if any(field != 'Bool' and field not in public_names
                   for _, fields in kind.variants() for field in fields):
                fail('S_VISIBILITY', 'public outcome payloads require public type contracts', token)
        for name in self.public_sum_names:
            public_outcome(self.sums[name], parser.sum_tokens[name])
        for fn in self.functions.values():
            if fn.name in public_names:
                for kind in (*fn.annotations.values(), fn.result):
                    public_outcome(kind, fn.token)
        self.core_instances, self.resource_core_types = {}, {}
        from .host_views import prepare as prepare_hosts
        prepare_hosts(self, parser)
        prepare_word_spans(self, parser, groups)
        from .byte_calls import prepare as prepare_bytes
        prepare_bytes(self,parser)
        from .operation_units import prepare
        prepare(self, parser)
        self.prepare_core_instances()
        self.variant_providers, self.variant_bindings = {}, {}
        self.variant_types = set()
        if library is not None:
            resources = {name: self.resource_core_names.get(name, name) for name in self.resources}
            for fn in self.functions.values():
                if fn.body is not None or fn.core_target is not None or not isinstance(fn.result, str):
                    continue
                outcome = self.sums.get(fn.result)
                if outcome is None:
                    continue
                try:
                    owner_inputs = tuple((arg.text, resources[kind.text], fn.modes.get(arg.text))
                                         for arg, kind in fn.params if kind is not None and kind.text in resources)
                    plan = library.variant_call(fn.name, [arg.text for arg, _ in fn.params],
                                                outcome, resources, owner_inputs)
                except ValueError as error:
                    fail('S_LIBRARY', str(error), fn.token)
                if plan is not None:
                    self.variant_providers[fn.name] = plan
                    self.variant_types.add(outcome)
        self.nodes, self.stored, self.calls, self.conversions = [], [], {}, []
        self.count_indices, self.count_loops = set(), []
        self.constructor_names = {'Ok', 'Err'}
        for kind in self.sums.values():
            if self.owns(kind) and kind not in self.variant_types:
                # The owner binder transports one scalar beside the owner.
                # Wider copyable sums must not silently widen that contract.
                if any(len(fields) > 2 for _, fields in kind.variants()):
                    fail('S_UNSUPPORTED', 'owner outcomes admit at most one scalar beside the owner', parser.sum_tokens[kind.name])
                owners = [[p for p in fields if p in self.resources] for _, fields in kind.variants()]
                if ({tag for tag, _ in kind.variants()} != {'Ok', 'Err'} or
                        any(len(group) != 1 for group in owners)):
                    fail('S_RESOURCE', 'owner outcomes require one owner type on each of Ok and Err', parser.sum_tokens[kind.name])
            for tag, payloads in kind.variants():
                self.constructor_names.add(tag)
                for payload in payloads:
                    if payload not in self.resources and payload not in self.records:
                        self.scalar_type(payload, parser.sum_tokens[kind.name])
        for fn in self.functions.values():
            if isinstance(fn.result, str) and fn.result in self.records:
                if fn.body is None and fn.name not in self.package_calls:
                    fail('S_UNSUPPORTED', 'record results require a Surface helper', fn.token)
                if fn.name in public_names and fn.result not in self.public_record_names:
                    fail('S_VISIBILITY', 'public signatures cannot expose private records', fn.token)
            owner_result = isinstance(fn.result, ResultType) and fn.result.ok in self.resources
            owner_sum = self.sums.get(fn.result) if isinstance(fn.result, str) else None
            transition = owner_sum is not None and self.owns(owner_sum) and fn.name not in self.variant_providers
            if owner_result:
                if fn.body is not None or fn.public:
                    fail('S_RESOURCE', 'owner results require a private acquisition prototype', fn.token)
                self.scalar_type(fn.result.err, fn.token)
            elif owner_sum in self.variant_types and self.owns(owner_sum) and fn.name not in self.variant_providers:
                fail('S_RESOURCE', 'an owning variant result requires a private typed provider', fn.token)
            elif transition:
                if fn.body is not None or fn.public:
                    fail('S_RESOURCE', 'owner outcomes require a private Core transition prototype', fn.token)
                fn.result = owner_sum
            elif not (isinstance(fn.result, str) and fn.result in self._owned_record_schemas):
                fn.result = self.named_type(fn.result, fn.token).name
            if isinstance(fn.result, OutcomeType) and fn.result.payloads(fn.name) is not None:
                fail('S_DUPLICATE', f'{fn.name} also names an alternative of {fn.result}; rename the helper', fn.token)
            owners = []
            for param, kind in fn.params:
                mode = fn.modes.get(param.text)
                annotation = fn.annotations.get(param.text)
                if is_byte_type(self, annotation) and mode == 'edit':
                    fn.parameter_types.append(Type(MutableBytesType()))
                elif is_readonly_type(self, annotation):
                    if mode != 'view':
                        fail('S_VIEW','read-only roots require explicit view access',param)
                    fn.parameter_types.append(Type(annotation))
                elif isinstance(annotation, str) and annotation in self._owned_record_schemas:
                    # The descriptor is bound after Core terminals; preserve its
                    # exact Source identity while typing this private take input.
                    owners.append((param.text, annotation, mode))
                    fn.parameter_types.append(Type(annotation))
                elif isinstance(annotation, str) and annotation in self.records:
                    if (fn.body is None and fn.name not in self.package_calls) or mode:
                        fail('S_UNSUPPORTED', 'record inputs require explicit Source value helpers', param)
                    if fn.name in public_names and annotation not in self.public_record_names:
                        fail('S_VISIBILITY', 'public signatures cannot expose private records', param)
                    fn.parameter_types.append(Type(self.records[annotation]))
                elif isinstance(annotation, ResultType) and annotation in self._owned_result_kinds:
                    owners.append((param.text, annotation, mode))
                    fn.parameter_types.append(Type(annotation))
                elif isinstance(annotation, OutcomeType) or annotation in self.sums:
                    if (fn.body is None and fn.name not in self.package_calls) or mode:
                        fail('S_UNSUPPORTED', 'copyable outcome inputs require a Surface body and value access', param)
                    value_type = self.named_type(annotation, kind)
                    if self.owns(value_type.root().name):
                        fail('S_RESOURCE', 'an owning alternative must be matched before crossing a word-valued helper boundary', param)
                    fn.parameter_types.append(value_type)
                elif kind and kind.text in self.resources:
                    if kind.text in self.operation_roots:
                        if fn.public or mode != 'view':
                            fail('S_OPERATION', 'an exact view requires private explicit view access', param)
                    elif kind.text in self.pending_resources:
                        if fn.public or mode != 'take':
                            fail('S_OPERATION', 'a pending duty requires private explicit take access', param)
                    elif fn.public or mode not in ('edit', 'take'):
                        fail('S_RESOURCE', 'private owner inputs require edit/take', param)
                    owners.append((param.text, kind.text, mode))
                    fn.parameter_types.append(Type(kind.text))
                else:
                    if mode == 'view' and kind is None and self.host_schemas:
                        fail('S_SIGNATURE', 'incoming views require an explicit type and view signature', param)
                    if mode == 'view' and kind is None and self.has_word_spans:
                        fail('S_VIEW', 'Words roots require an explicit Words/view signature', param)
                    if self.host_schemas and mode == 'view' and kind is not None and annotation != 'Bool' and annotation not in self.domains:
                        self.scalar_type(annotation, kind)
                    if mode:
                        fail('S_RESOURCE', 'access modes require an opaque owner input', param)
                    fn.parameter_types.append(self.scalar_type(kind.text, kind) if kind else Type())
            if fn.body is not None:
                from .operation_units import signature
                if not signature(self, fn, owners):
                    if len(owners) > 1:
                        fail('S_RESOURCE', 'a Surface helper supports at most one ordinary owner', fn.token)
                    if any(mode == 'take' for _, _, mode in owners) and any(
                            is_readonly_type(self, kind.root().name) for kind in fn.parameter_types):
                        fail('S_RESOURCE', 'ordinary consuming helpers require copyable nonowner inputs', fn.token)
            if fn.body is None:
                if fn.name in self.package_calls:
                    continue
                if fn.name in self.operation_sinks:
                    self.externals[fn.name] = self.operation_sinks[fn.name]
                    continue
                if any(kind is None for _, kind in fn.params):
                    fail('S_SIGNATURE', 'Core prototypes require explicit parameter domains', fn.token)
                structured = library is not None and isinstance(fn.result, SumType) and not transition
                if library is None or fn.public or not (isinstance(fn.result, ResultType) or transition or structured):
                    fail('S_LIBRARY', 'Core prototypes require --core-library, private visibility and a scalar Result', fn.token)
                try:
                    parameters = [token.text for token, _ in fn.params]
                    instance = self.core_instances.get(fn.name)
                    mutable_inputs = [token.text for (token, _), kind in zip(fn.params, fn.parameter_types)
                                      if is_mutable_byte_type(self, kind.root().name)]
                    if mutable_inputs:
                        if (owners or instance or len(mutable_inputs) != 1 or
                                set(dict(fn.result.variants())) != {'Ok', 'Err'}):
                            fail('S_LIBRARY', 'mutable byte bindings require an exact private scalar outcome', fn.token)
                        counts = tuple(len(fn.result.payloads(tag)) for tag in ('Ok', 'Err'))
                        self.externals[fn.name] = library.bind_mutable_byte_outcome(
                            fn.name, parameters, mutable_inputs[0], *counts)
                        continue
                    if fn.name in self.variant_providers:
                        plan = self.variant_providers[fn.name]
                        if ((owners and not plan.consumed_inputs) or
                                any(is_readonly_type(self,k.root().name) for k in fn.parameter_types)):
                            fail('S_LIBRARY', 'nominal variant calls require retained scalars or one checked take owner', fn.token)
                        self.externals[fn.name] = self.variant_providers[fn.name]
                        continue
                    if structured:
                        if not library.experimental_word_outcomes:
                            fail('S_LIBRARY', 'expected a checked Core variant result', fn.token)
                        if (owners or instance or set(dict(fn.result.variants())) != {'Ok', 'Err'} or
                                any(isinstance(kind.root().name, OutcomeType) for kind in fn.parameter_types)):
                            fail('S_LIBRARY', 'structured word calls require scalar inputs and exactly Ok/Err alternatives', fn.token)
                        byte_inputs=[token.text for (token,_),kind in zip(fn.params,fn.parameter_types)
                                     if is_byte_type(self,kind.root().name)]
                        span_inputs=[token.text for (token,_),kind in zip(fn.params,fn.parameter_types)
                                     if is_word_span_type(self,kind.root().name)]
                        counts=(len(fn.result.payloads('Ok')),len(fn.result.payloads('Err')))
                        host_inputs = [(token.text, kind.root().name.name)
                                       for (token, _), kind in zip(fn.params, fn.parameter_types)
                                       if isinstance(kind.root().name, HostType)]
                        self.externals[fn.name] = (library.bind_host_outcome(fn.name,parameters,host_inputs,*counts)
                            if host_inputs else library.bind_word_span_outcome(fn.name,parameters,span_inputs[0],*counts)
                            if span_inputs else library.bind_byte_outcome(fn.name,parameters,byte_inputs[0],*counts)
                            if byte_inputs else library.bind_outcome(fn.name,parameters,*counts))
                        continue
                    if transition:
                        if instance:
                            fail('S_LIBRARY', 'explicit Core transition instances require a separate profile', fn.token)
                        if len(owners) != 1:
                            fail('S_RESOURCE', 'a transition requires exactly one input owner', fn.token)
                        scalar_kinds = tuple(next((p for p in fn.result.payloads(tag) if p not in self.resources), None)
                                             for tag in ('Ok', 'Err'))
                        singletons = tuple(0 if kind is None else self.domains[kind][0]
                            if kind in self.domains and self.domains[kind][0] == self.domains[kind][1] else None
                            for kind in scalar_kinds)
                        owner, nominal, mode = owners[0]
                        output = next(p for p in fn.result.payloads('Ok') if p in self.resources)
                        error_output = next(p for p in fn.result.payloads('Err') if p in self.resources)
                        if any(kind in self.resource_core_types for kind in (nominal, output, error_output)):
                            fail('S_LIBRARY', 'explicit instance resources cannot use implicit transitions', fn.token)
                        self.externals[fn.name] = library.bind_transition(fn.name, parameters, nominal, mode,
                            owner, output, scalar_kinds, singletons, error_output)
                        continue
                    ranges = [self.domains.get(kind, (0, 1)) for kind in (fn.result.ok, fn.result.err)]
                    singletons = tuple(low if low == high else None for low, high in ranges)
                    if owner_result or owners:
                        if len(owners) > 1 or (owner_result and owners):
                            fail('S_RESOURCE', 'one owner per Core call; transfers are not admitted', fn.token)
                        owner, nominal, mode = owners[0] if owners else (None, fn.result.ok, 'acquire')
                        if owner_result: singletons = (0, singletons[1])
                        if instance:
                            ty = self.resource_core_types.get(nominal)
                            if ty is None:
                                fail('S_LIBRARY', 'explicit owner instance requires an explicit resource finalizer', fn.token)
                            actual, _ = instance.owner_type()
                            if actual != ty:
                                fail('S_LIBRARY', 'instance owner type differs from the selected resource finalizer', fn.token)
                            plan = instance.library._bind_owner_type(instance.procedure['name'], parameters,
                                nominal, ty, mode, owner, singletons, require_retained_inputs=False)
                            self.externals[fn.name] = replace(plan, procedure=instance.callee)
                        else:
                            if nominal in self.resource_core_types:
                                fail('S_LIBRARY', 'explicit instance resources require explicit operation targets', fn.token)
                            self.externals[fn.name] = library.bind_owner(fn.name, parameters, nominal, mode, owner, singletons)
                    else:
                        if instance:
                            plan = instance.library.bind(instance.procedure['name'], parameters, singletons)
                            self.externals[fn.name] = replace(plan, procedure=instance.callee)
                        else:
                            self.externals[fn.name] = library.bind(fn.name, parameters, singletons)
                except ValueError as error:
                    fail('S_LIBRARY', str(error), fn.token)
        for nominal, token in self.resources.items():
            if token is None:
                continue
            plan = self.externals.get(token.text)
            if (not isinstance(plan, OwnerCall) or plan.mode != 'take' or plan.nominal != nominal or
                    plan.inputs != (plan.owner,)):
                fail('S_RESOURCE', 'trap finalizer must consume only this owner on both exits', token)
        self.owned_records = describe(self, owned_schemas)
        from .owned_results import describe as describe_results
        self.owned_results = describe_results(self, self._owned_result_kinds)
        from .inference import infer_outcome_inputs
        infer_outcome_inputs(self)
        # Inference learns logical contracts, including parsed typed-local
        # anchors. Rebuild their derived placement from the current records
        # before any body binding or transport can consume a parameter width.
        for fn in self.functions.values():
            for (token, _), kind in zip(fn.params, fn.parameter_types):
                root = kind.root()
                if isinstance(root.name, OutcomeType):
                    root.name = self.normalize_outcome(root.name, token)
        # Retain the exact entry facts learned before ordinary body checking.
        # A later assignment cannot invent a record parameter's entry type.
        record_inputs = {(fn.name, token.text): kind.root().name
            for fn in self.functions.values() for (token, _), kind in zip(fn.params, fn.parameter_types)
            if isinstance(kind.root().name, RecordType)}
        source_public = {name for group in groups for name in (group.public or ())}
        for fn in self.functions.values():
            self.current = fn
            scope = {}
            for parameter_index, ((token, _), kind) in enumerate(zip(fn.params, fn.parameter_types)):
                if token.text in scope:
                    fail('S_DUPLICATE', 'duplicate parameter', token)
                binding = Binding(token.text, token, kind)
                if hasattr(fn, '_scope_parameters'):
                    binding._scope_parameter = fn._scope_parameters[parameter_index]
                scope[token.text] = binding; fn.bindings.append(binding)
            from .operation_units import bind_parameters
            bind_parameters(self, fn)
            self.calls[fn.name] = set()
            if fn.body is None:
                continue
            if not self.statements(fn.body, [scope], 0, reuse_scope=True):
                fail('S_RETURN', 'function can finish without returning a value', fn.token)
        # Apply conversion context only after all call/body constraints are known.
        # A cast's destination must not prematurely fix a private input's domain.
        contexts = {}
        for node in self.conversions:
            operand = node.children[0].type.root()
            if operand.name is None:
                contexts.setdefault(operand, []).append(node)
        for operand, nodes in contexts.items():
            if len({node.value for node in nodes}) != 1:
                fail('S_INFERENCE', 'ambiguous conversion operand contract; add an annotation', nodes[0].token)
            unify(operand, nodes[0].type, nodes[0].token)
        from .owned_checking import resolved_inputs
        resolved_inputs(self)
        from .owned_result_checking import resolved_inputs as resolved_result_inputs
        resolved_result_inputs(self)
        for fn in self.functions.values():
            for (token, _), kind in zip(fn.params, fn.parameter_types):
                if kind.root().name is None:
                    fail('S_INFERENCE', 'unresolved private parameter contract; add an annotation', token)
                if isinstance(kind.root().name, RecordType) and fn.annotations.get(token.text) != kind.root().name.name:
                    if fn.name in source_public or fn.body is None or fn.modes.get(token.text):
                        fail('S_SIGNATURE', 'record input inference requires a private value helper', token)
                    if record_inputs.get((fn.name, token.text)) != kind.root().name:
                        fail('S_INFERENCE', 'assignment cannot establish a record input contract', token)
                if isinstance(kind.root().name, HostType) and (
                        fn.annotations.get(token.text) != kind.root().name or fn.modes.get(token.text) != 'view'):
                    fail('S_SIGNATURE', 'host inputs require an explicit host type and view signature', token)
                if is_mutable_byte_type(self, kind.root().name) and (
                        fn.annotations.get(token.text) != 'Bytes' or fn.modes.get(token.text) != 'edit'):
                    fail('S_VIEW', 'mutable roots require an explicit Bytes/edit signature', token)
                if is_byte_type(self,kind.root().name) and (fn.annotations.get(token.text)!='Bytes' or fn.modes.get(token.text)!='view'):
                    fail('S_VIEW','byte roots require an explicit Bytes/view signature',token)
                if is_word_span_type(self,kind.root().name) and (fn.annotations.get(token.text)!='Words' or fn.modes.get(token.text)!='view'):
                    fail('S_VIEW','word spans require an explicit Words/view signature',token)
                if (kind.root().name in self.resources and
                        fn.annotations.get(token.text) != kind.root().name):
                    fail('S_RESOURCE', 'owner inputs require an explicit resource type and access mode', token)
        for count in getattr(self, 'shift_counts', ()):
            actual = count.type.root().name
            if actual is None:
                fail('S_INFERENCE', 'shift count requires an independently determined numeric domain', count.token)
            if actual not in self.domains:
                fail('S_TYPE', 'shift count requires a nominal numeric domain', count.token)
        from .view_values import validate_indices as validate_view_indices
        validate_view_indices(self)
        for index in getattr(self, 'host_indices', ()):
            actual = index.type.root().name
            if actual is None:
                fail('S_INFERENCE', 'host index requires a determined numeric domain', index.token)
            if actual not in self.domains:
                fail('S_TYPE', 'host indices require a numeric domain', index.token)
        for node in self.nodes:
            name = node.type.root().name
            if name is None:
                fail('S_INFERENCE', 'unresolved numeric contract; add an annotation', node.token)
            if node.kind == 'int' and name == 'Bool':
                fail('S_TYPE', 'integer is not Bool', node.token)
            if node.kind == 'int' and node.value > MAX_NUMERIC:
                fail('S_UNSUPPORTED', 'operation literal exceeds the scalar-0 arithmetic budget', node.token)
            if node.kind == 'binary' and node.value in ('+%', '-%', '*%') and self.domains.get(name) != (0, MAX_NUMERIC):
                fail('S_TYPE', 'wrapping arithmetic requires an unsigned full-word domain', node.token)
            if node.kind == 'binary' and node.value in ('+', '-', '*', '/', '%', '&', '|', '^', '<<', '>>', '<', '<=', '>', '>='):
                if node.children[0].type.root().name == 'Bool':
                    fail('S_TYPE', 'numeric operation on Bool', node.token)
        from .signed_numeric import validate as validate_signed
        validate_signed(self)
        from .count_iteration import validate as validate_counts
        validate_counts(self)
        for node in reversed(self.nodes):
            self.constant_value(node)
        for node in self.stored:
            self.check_constant_range(node)
        self.call_heights = {}
        for name in self.functions:
            self.check_calls(name, [])
        from .effects import validate as validate_effects
        validate_effects(self)
        from .scalar_tasks import validate as validate_scalar_tasks
        validate_scalar_tasks(self)

    def prepare_records(self, tokens, fallback):
        # Named edges avoid recursive structural hashing. Resolve every record,
        # including unused declarations, before computing any expanded layout.
        if len(self.records) + sum(len(record.fields) for record in self.records.values()) > 8192:
            fail('S_LIMIT', 'record dependency graph exceeds the source node budget', fallback)
        dependencies, parents = {}, {name: [] for name in self.records}
        for name, record in self.records.items():
            token = tokens.get(name, fallback)
            dependencies[name] = set()
            for _, kind in record.fields:
                if kind in self.records:
                    if kind.rpartition('.')[0] != name.rpartition('.')[0]:
                        fail('S_TYPE', 'nested records must belong to the same module', token)
                    if kind not in dependencies[name]:
                        dependencies[name].add(kind)
                        parents[kind].append(name)
                else:
                    if isinstance(kind, (HostType, OutcomeType)) or kind in self.resources or kind in self.sums:
                        fail('S_UNSUPPORTED', 'record leaves require scalar numeric domains or Bool', token)
                    self.scalar_type(kind, token)
        ready = [name for name, children in dependencies.items() if not children]
        for name in ready:
            for parent in parents[name]:
                dependencies[parent].remove(name)
                if not dependencies[parent]:
                    ready.append(parent)
        if len(ready) != len(self.records):
            name = next(name for name, children in dependencies.items() if children)
            fail('S_TYPE', 'cyclic by-value record fields have no finite layout', tokens.get(name, fallback))
        resolved = {}
        for name in ready:
            record = self.records[name]
            leaves = []
            for _, kind in record.fields:
                fields = resolved[kind].leaf_types if kind in self.records else (kind,)
                if len(leaves) + len(fields) > 256:
                    fail('S_LIMIT', 'record layout exceeds the generated slot budget', tokens.get(name, fallback))
                leaves.extend(fields)
            resolved[name] = replace(record, leaf_types=tuple(leaves))
        self.records = {name: resolved[name] for name in self.records}

    def _validate_ownership(self):
        if self.resources:
            from .ownership import check_ownership
            check_ownership(self)
        self._ownership_validated = True

    def owns(self, kind):
        return isinstance(kind, OutcomeType) and any(
            p in self.resources or p in getattr(self, '_owned_record_schemas', {})
            for _, fields in kind.variants() for p in fields)

    def record_outcome(self, kind):
        kind = self.sums.get(kind, kind) if isinstance(kind, str) else kind
        return isinstance(kind, OutcomeType) and any(
            field in self.records for _, fields in kind.variants() for field in fields)

    def normalize_outcome(self, kind, token):
        if isinstance(kind, ResultType) and kind in self._owned_result_kinds:
            return kind
        if not self.record_outcome(kind):
            return replace(kind, layouts=()) if getattr(kind, 'layouts', ()) else kind
        layouts = []
        for _, fields in kind.variants():
            if len(fields) > 3:
                fail('S_UNSUPPORTED', 'named outcomes admit at most three logical payloads', token)
            leaves = []
            for field in fields:
                if field in self.records:
                    part = self.records[field].leaf_types
                else:
                    if isinstance(field, (HostType, OutcomeType)) or field in self.resources or field in self.sums:
                        fail('S_UNSUPPORTED', 'record outcomes require copyable scalar or record arms', token)
                    self.scalar_type(field, token)
                    part = (field,)
                # Check cumulative words before expanding the next logical field.
                if 1 + len(leaves) + len(part) > 256:
                    fail('S_LIMIT', 'outcome layout exceeds the generated slot budget', token)
                leaves.extend(part)
            layouts.append(tuple(leaves))
        return replace(kind, layouts=tuple(layouts))

    def named_type(self, name, token):
        if isinstance(name, ResultType) and name in self._owned_result_kinds:
            return Type(name)
        if isinstance(name, RecordType):
            return Type(name)
        if isinstance(name, str) and name in self.owned_records:
            return Type(name)
        if isinstance(name, str) and name in self.records:
            return Type(self.records[name])
        resolved = self.sums.get(name, name) if isinstance(name, str) else name
        if self.owns(resolved) and resolved not in self.variant_types:
            fail('S_RESOURCE', 'owner outcomes require a direct match of a private Core transition', token)
        if isinstance(name, ResultType):
            if self.record_outcome(name):
                return Type(self.normalize_outcome(name, token))
            self.scalar_type(name.ok, token); self.scalar_type(name.err, token)
            return Type(self.normalize_outcome(name, token))
        if isinstance(name, SumType):
            return Type(self.normalize_outcome(name, token))
        if name in self.sums:
            return Type(self.sums[name])
        return self.scalar_type(name, token)

    def scalar_type(self, name, token):
        if isinstance(name, str) and name in self.resources:
            fail('S_RESOURCE', 'opaque owners are not copyable scalar values', token)
        if isinstance(name, RecordType) or name in self.records:
            fail('S_UNSUPPORTED', 'nested record payloads require a separate profile', token)
        if isinstance(name, OutcomeType) or name in self.sums:
            fail('S_UNSUPPORTED', 'outcome parameters and nested payloads are outside scalar-0', token)
        if name != 'Bool' and name not in self.domains:
            fail('S_TYPE', f'unknown type {name}', token)
        return Type(name)

    def lookup(self, scopes, node):
        for scope in reversed(scopes):
            if node.token.text in scope:
                return scope[node.token.text]
        fail('S_NAME', f'unbound name {node.token.text}', node.token)

    def expression(self, node, scopes, depth=0):
        if depth > 64:
            fail('S_LIMIT', 'semantic expression depth exceeds 64', node.token)
        self.nodes.append(node)
        if node.kind in ('task_spawn', 'task_await'):
            fail('S_SCOPE', 'spawn/await require the selected complete task-scope shape', node.token)
        if node.kind == 'name':
            node.binding = self.lookup(scopes, node)
            if is_readonly_type(self,node.binding.type.root().name):
                fail('S_VIEW','a read-only root is available only as a view call argument',node.token)
            if node.binding.type.root().name in self.resources or node.binding.type.root().name in self.owned_records:
                fail('S_RESOURCE', 'owner use requires an edit/take argument', node.token)
            if isinstance(node.binding.type.root().name, OutcomeType):
                fail('S_TYPE', 'Result value requires a Result binding, return or match', node.token)
            unify(node.type, node.binding.type, node.token)
        elif node.kind == 'field':
            from .host_views import path as host_field
            descriptor = host_field(self, node, scopes, depth=depth)
            if descriptor is not None:
                binding, steps, physical = descriptor
                if physical == 'word':
                    fail('S_UNSUPPORTED', 'host word fields require an immediate explicit domain conversion', node.token)
                node.binding = binding
                if isinstance(binding.type.root().name, HostCaptureType) or len(steps[0]) == 4:
                    node.kind, node.value = 'host_bool_slice', steps
                elif len(steps) == 1:
                    host, member, _ = steps[0]
                    node.kind, node.value = 'host_bool_field', (host, member)
                else:
                    node.kind, node.value = 'host_bool_path', steps
                unify(node.type, Type('Bool'), node.token)
                return
            value = node.children[0]
            self.expression(value, scopes, depth + 1)
            record = value.type.root().name
            if record is None:
                fail('S_INFERENCE', 'record projection requires an exact input contract; add an annotation', value.token)
            if not isinstance(record, RecordType) or node.value not in dict(record.fields):
                fail('S_TYPE', f'unknown record field {node.value}', node.token)
            unify(node.type, self.named_type(dict(record.fields)[node.value], node.token), node.token)
        elif node.kind == 'bool':
            unify(node.type, Type('Bool'), node.token)
        elif node.kind == 'host_index':
            from .host_views import path as host_path
            host_path(self, node, scopes, depth=depth)
            fail('S_UNSUPPORTED', 'indexed host elements are not Source values', node.token)
        elif node.kind=='byte_window':
            fail('S_VIEW','byte windows are call-local arguments, not stored values',node.token)
        elif node.kind == 'int':
            pass
        elif node.kind == 'propagate':
            if not isinstance(self.current.result, ResultType):
                fail('S_RESULT', 'propagation requires an enclosing Result return contract', node.token)
            kind = self.result_value(node.children[0], scopes)
            if not isinstance(kind, ResultType):
                fail('S_RESULT', 'propagation requires a Result operand', node.token)
            if kind.err != self.current.result.err:
                fail('S_TYPE', 'propagated error contracts must match exactly', node.token)
            unify(node.type, self.named_type(kind.ok, node.token), node.token)
        elif node.kind == 'neg':
            self.expression(node.children[0], scopes, depth + 1)
            unify(node.type, node.children[0].type, node.token)
        elif node.kind == 'not':
            self.expression(node.children[0], scopes, depth + 1)
            unify(node.children[0].type, Type('Bool'), node.token)
            unify(node.type, Type('Bool'), node.token)
        elif node.kind == 'binary':
            if node.value in ('==', '!='):
                from .host_views import text_comparison
                descriptors = text_comparison(self, node, scopes, depth=depth)
                if descriptors is not None:
                    node.kind, node.value = 'host_text_compare', (node.value, descriptors)
                    unify(node.type, Type('Bool'), node.token)
                    return
            left, right = node.children
            self.expression(left, scopes, depth + 1)
            if node.value in ('<<', '>>'):
                if right.kind in ('int', 'shift_count'):
                    if right.value < 0:
                        fail('S_UNSUPPORTED', 'shift count literal cannot be negative', right.token)
                    if right.value > MAX_NUMERIC:
                        fail('S_UNSUPPORTED', 'shift count literal exceeds unsigned word transport', right.token)
                    # This exact contextual operand is not a stored/inferred
                    # nominal value. In particular literal0 need not fit data.
                    right.kind, right.constant = 'shift_count', right.value
                else:
                    self.expression(right, scopes, depth + 1)
                    if not hasattr(self, 'shift_counts'):
                        self.shift_counts = []
                    self.shift_counts.append(right)
                if isinstance(left.type.root().name, RecordType):
                    fail('S_TYPE', 'shift data requires a nominal numeric domain', left.token)
                unify(node.type, left.type, node.token)
                return
            self.expression(right, scopes, depth + 1)
            if any(isinstance(value.type.root().name, RecordType) for value in (left, right)):
                fail('S_TYPE', 'record values require scalar field projection', node.token)
            unify(left.type, right.type, node.token)
            if node.value in ('&&', '||'):
                unify(left.type, Type('Bool'), node.token)
            if node.value in ('+', '-', '*', '+%', '-%', '*%', '/', '%', '&', '|', '^'):
                unify(node.type, left.type, node.token)
            else:
                unify(node.type, Type('Bool'), node.token)
        elif node.kind == 'call':
            if node.value in self.owned_records:
                from .owned_checking import construct
                construct(self, node, scopes, depth)
            elif node.value in self.records:
                record = self.records[node.value]
                if len(node.children) != len(record.fields):
                    fail('S_ARITY', f'{record.name} expects {len(record.fields)} fields', node.token)
                for child, (_, kind) in zip(node.children, record.fields):
                    self.expression(child, scopes, depth + 1)
                    unify(child.type, self.named_type(kind, child.token), child.token)
                    self.stored.append(child)
                node.kind = 'record'
                unify(node.type, Type(record), node.token)
            elif node.value in self.domains:
                if len(node.children) != 1:
                    fail('S_ARITY', 'domain conversion expects one argument', node.token)
                from .view_values import conversion as view_conversion
                if view_conversion(self, node, scopes, depth + 1):
                    return
                from .host_views import path as host_field
                descriptor = host_field(self, node.children[0], scopes, depth=depth + 1)
                if descriptor is not None and descriptor[-1] == 'word':
                    binding, steps, _ = descriptor
                    # A fused read has a post-guard domain, never a raw operand
                    # unified with that domain by deferred conversion inference.
                    domain, node.binding = node.value, binding
                    if isinstance(binding.type.root().name, HostCaptureType) or len(steps[0]) == 4:
                        node.kind, node.value = 'host_word_slice', (domain, steps)
                    elif len(steps) == 1:
                        host, member, _ = steps[0]
                        node.kind, node.value = 'host_word_convert', (domain, host, member)
                    else:
                        node.kind, node.value = 'host_word_path', (domain, steps)
                    unify(node.type, Type(domain), node.token)
                    return
                self.expression(node.children[0], scopes, depth + 1)
                if isinstance(node.children[0].type.root().name, RecordType):
                    fail('S_TYPE', 'record values cannot convert to scalar domains', node.token)
                node.kind = 'convert'
                unify(node.type, Type(node.value), node.token)
                self.conversions.append(node)
            else:
                fn = self.functions.get(node.value)
                if fn is None:
                    fail('S_NAME', f'unknown function {node.value}', node.token)
                if fn.result in self.owned_records or fn.result in self._owned_result_kinds:
                    fail('S_RESOURCE', 'wrapper result requires a fresh local binding', node.token)
                if isinstance(fn.result, OutcomeType):
                    fail('S_UNSUPPORTED', 'Result calls require a binding, assignment, return or match', node.token)
                self.call_arguments(node, fn, scopes, depth + 1)
                unify(node.type, Type(fn.result), node.token)

    def call_arguments(self, node, fn, scopes, depth=0):
        if len(node.children) != len(fn.params):
            fail('S_ARITY', f'{node.value} expects {len(fn.params)} arguments', node.token)
        for arg, kind in zip(node.children, fn.parameter_types):
            if arg.kind == 'name' and isinstance(self.lookup(scopes, arg).type.root().name, HostCaptureType):
                fail('S_VIEW', 'captured host views cannot be helper actuals', arg.token)
            expected = kind.root().name
            if isinstance(expected, HostType):
                from .host_views import argument
                argument(self, arg, expected, scopes)
            elif isinstance(expected, ResultType) and expected in self._owned_result_kinds:
                if arg.kind != 'name':
                    fail('S_RESOURCE', 'carrier argument requires its available named local', arg.token)
                arg.binding = self.lookup(scopes, arg)
                arg.type = arg.binding.type
                if arg.type.root().name != expected:
                    fail('S_TYPE', 'carrier argument requires the exact owning Result contract', arg.token)
            elif isinstance(expected, OutcomeType):
                self.result_value(arg, scopes, expected)
            elif is_mutable_byte_type(self, expected):
                from .byte_calls import argument
                argument(self, arg, fn, scopes, mutable=True)
            elif is_byte_type(self,expected):
                from .byte_calls import argument
                argument(self,arg,fn,scopes)
            elif is_word_span_type(self,expected):
                word_span_argument(self, arg, fn, scopes)
            elif expected in self.resources or expected in self.owned_records:
                if arg.kind != 'name':
                    fail('S_RESOURCE', 'owner argument must name its original local', arg.token)
                arg.binding = self.lookup(scopes, arg); arg.type = arg.binding.type
                actual = arg.type.root().name
                if actual != expected and (actual is not None or expected in self.owned_records):
                    fail('S_TYPE', f'{fn.name} requires {expected}; {arg.value} holds {actual}', arg.token)
            else:
                if expected is None and arg.kind == 'name' and isinstance(self.lookup(scopes, arg).type.root().name, HostType):
                    fail('S_SIGNATURE', 'host helper inputs require explicit host annotations', arg.token)
                if expected is None and self.is_result_value(arg, scopes):
                    if arg.kind == 'call' and arg.constructor_name in self.constructor_names and arg.value not in self.functions:
                        fail('S_INFERENCE', 'constructor needs a determined private outcome contract; add an annotation', arg.token)
                    fail('S_TYPE', 'outcome arguments require an explicit private parameter contract', arg.token)
                self.expression(arg, scopes, depth)
            unify(arg.type, kind, arg.token); self.stored.append(arg)
        host_roots = [arg.binding for arg, kind in zip(node.children, fn.parameter_types)
                      if isinstance(kind.root().name, HostType)]
        if len(host_roots) != len(set(host_roots)):
            fail('S_VIEW', 'the first host profile requires distinct incoming roots per call', node.token)
        from .operation_units import check_call
        check_call(self, node, fn)
        self.calls[self.current.name].add(fn.name)

    def result_value(self, node, scopes, expected=None, allow_owner=False):
        """Check a complete Result value; scalar payloads remain copyable.

        Constructors require a closed context. No partial Result inference or
        implicit lifting of scalars is introduced by local storage.
        """
        if isinstance(expected, ResultType) and expected in self._owned_result_kinds:
            fail('S_UNSUPPORTED', 'owned results require immediate factory return or matching', node.token)
        if node.kind == 'name':
            node.binding = self.lookup(scopes, node)
            kind = node.binding.type.root().name
            if isinstance(kind, ResultType) and kind in self._owned_result_kinds:
                fail('S_RESOURCE', 'stored owning results require destructive matching, not copying', node.token)
            if isinstance(kind, HostCaptureType):
                fail('S_VIEW', 'captured host views are not outcome values', node.token)
        elif node.kind == 'call' and expected is not None and expected.payloads(node.constructor_name) is not None:
            if self.owns(expected) and expected in self.variant_types:
                fail('S_RESOURCE', 'owning alternatives are constructed by their declaring Core provider', node.token)
            payloads = expected.payloads(node.constructor_name)
            if len(node.children) != len(payloads):
                fail('S_ARITY', f'{node.value} expects {len(payloads)} payloads', node.token)
            for payload, kind in zip(node.children, payloads):
                self.expression(payload, scopes)
                unify(payload.type, self.named_type(kind, payload.token) if kind in self.records else Type(kind), payload.token)
                self.stored.append(payload)
            node.value = node.constructor_name
            node.kind = 'result'; kind = expected
        elif node.kind == 'call':
            fn = self.functions.get(node.value)
            if fn is None:
                if node.constructor_name in self.constructor_names:
                    if expected is not None:
                        fail('S_TYPE', f'{node.value} is not an alternative of {expected}', node.token)
                    fail('S_INFERENCE', 'outcome constructor needs an explicit matching contract', node.token)
                fail('S_NAME', f'unknown function {node.value}', node.token)
            kind = fn.result
            if isinstance(kind, ResultType) and kind in self._owned_result_kinds:
                fail('S_UNSUPPORTED', 'owning results require immediate matching', node.token)
            if isinstance(kind, OutcomeType):
                if self.owns(kind) and not allow_owner and fn.name not in self.variant_providers:
                    fail('S_RESOURCE', 'acquisition requires a direct match with an owner binding', node.token)
                self.call_arguments(node, fn, scopes)
        else:
            kind = None
        if not isinstance(kind, OutcomeType):
            fail('S_RESULT', 'expected an outcome constructor, local or helper call', node.token)
        if expected is not None and kind != expected:
            fail('S_TYPE', f'outcome contracts must match exactly: expected {expected}, found {kind}', node.token)
        node.type = Type(kind)
        return kind

    def is_result_value(self, node, scopes):
        if node.kind == 'name':
            return isinstance(self.lookup(scopes, node).type.root().name, OutcomeType)
        if node.kind == 'call':
            if node.value in self.domains:
                return False
            fn = self.functions.get(node.value)
            return isinstance(fn.result, OutcomeType) if fn else node.constructor_name in self.constructor_names
        return False

    def statements(self, statements, scopes, loop_depth, reuse_scope=False):
        scopes = scopes if reuse_scope else scopes + [{}]
        prefix = statements is self.current.body
        for statement in statements:
            if statement.kind == 'host_capture':
                if not prefix:
                    fail('S_UNSUPPORTED', 'host captures require a leading function declaration prefix', statement.token)
            else:
                prefix = False
        terminal = False
        for node in statements:
            if terminal:
                fail('S_UNSUPPORTED', 'unreachable statements are outside scalar-0', node.token)
            if node.kind == 'task_scope':
                from .scalar_tasks import check
                terminal = check(self, node, scopes, loop_depth)
            elif node.kind == 'host_capture':
                if node.token.text in scopes[-1]:
                    fail('S_DUPLICATE', 'duplicate host capture binding', node.token)
                from .host_views import capture
                kind, descriptor = capture(self, node.children[0], scopes)
                node.value, node.binding = descriptor, Binding(node.token.text, node.token, Type(kind))
                scopes[-1][node.token.text] = node.binding
                self.current.bindings.append(node.binding)
            elif node.kind == 'byte_store':
                from .view_values import check_store
                check_store(self, node, scopes)
            elif node.kind == 'field_assign':
                from .record_updates import check
                check(self, node, scopes)
            elif node.kind == 'record_bind':
                from .owned_checking import unpack
                if unpack(self, node, scopes):
                    continue
                value = node.children[0]
                if self.is_result_value(value, scopes):
                    fail('S_TYPE', 'record bindings require a copyable record value', value.token)
                self.expression(value, scopes)
                record = value.type.root().name
                if record is None:
                    code = 'S_INFERENCE' if value.kind == 'name' else 'S_TYPE'
                    fail(code, 'record binding requires an exact RHS record contract', value.token)
                if not isinstance(record, RecordType):
                    fail('S_TYPE', 'record bindings require a copyable record value', value.token)
                if len(node.value) != len(record.fields):
                    fail('S_ARITY', f'{record.name} has {len(record.fields)} fields', node.token)
                bindings, names = [], set()
                for token, (_, kind) in zip(node.value, record.fields):
                    if token.text == '_':
                        bindings.append(None)
                        continue
                    if token.text in names or token.text in scopes[-1]:
                        fail('S_DUPLICATE', 'duplicate local record binding', token)
                    names.add(token.text)
                    bindings.append(Binding(token.text, token, self.named_type(kind, token)))
                # RHS sees the complete old scope. Publish all new names only
                # after its exact nominal type and the complete pattern pass.
                node.binding = bindings
                self.stored.append(value)
                for binding in bindings:
                    if binding is not None:
                        scopes[-1][binding.name] = binding
                        self.current.bindings.append(binding)
            elif node.kind in ('bind', 'assign'):
                value = node.children[0]
                if node.kind == 'bind':
                    if node.token.text in scopes[-1]:
                        fail('S_DUPLICATE', 'duplicate local binding', node.token)
                    if is_word_span_type(self, node.value) or isinstance(node.value, HostType):
                        fail('S_VIEW', 'an incoming view cannot be stored as a local', node.token)
                    kind = self.named_type(node.value, node.token) if node.value else Type()
                    node.binding = Binding(node.token.text, node.token, kind)
                else:
                    node.binding = self.lookup(scopes, node)
                    if node.binding in getattr(self, 'count_indices', ()):
                        fail('S_CONTROL', 'count iteration indices cannot be assigned', node.token)
                expected = node.binding.type.root().name
                if is_readonly_type(self,expected):
                    fail('S_VIEW','an incoming read-only root cannot be rebound or assigned',node.token)
                if expected in self.resources or (node.kind == 'assign' and expected in self.owned_records):
                    fail('S_RESOURCE', 'owner custody cannot be replaced by assignment', node.token)
                from .owned_checking import bind_call
                from .owned_result_checking import bind_call as bind_owned_result, bind_propagated
                if bind_propagated(self, node, scopes, loop_depth):
                    pass
                elif bind_owned_result(self, node, scopes):
                    pass
                elif bind_call(self, node, scopes):
                    pass
                elif isinstance(expected, OutcomeType) or self.is_result_value(value, scopes):
                    if node.kind == 'assign' and not isinstance(expected, OutcomeType):
                        fail('S_TYPE', 'cannot assign a Result to a scalar binding', node.token)
                    self.result_value(value, scopes, expected if isinstance(expected, OutcomeType) else None)
                else:
                    self.expression(value, scopes)
                unify(node.binding.type, value.type, node.token); self.stored.append(value)
                plan = (self.variant_providers.get(value.value) if value.kind == 'call'
                        else self.variant_bindings.get(value.binding) if value.kind == 'name' else None)
                if node.kind == 'bind' and plan is not None and (plan.copyable or self.owns(value.type.root().name)):
                    self.variant_bindings[node.binding] = plan
                if node.kind == 'assign' and node.binding in self.variant_bindings:
                    if self.owns(node.binding.type.root().name):
                        fail('S_RESOURCE', 'an owning alternative must be consumed before replacement', node.token)
                    self.variant_bindings.pop(node.binding)
                if node.kind == 'bind':
                    scopes[-1][node.token.text] = node.binding
                    self.current.bindings.append(node.binding)
            elif node.kind == 'pattern_bind':
                from .pattern_bindings import check
                check(self, node, scopes, loop_depth)
            elif node.kind == 'refuse':
                terminal = True
            elif node.kind == 'return':
                from .owned_result_checking import return_value as return_owned_result
                if return_owned_result(self, node, scopes):
                    terminal = True
                    continue
                from .owned_checking import return_named
                if return_named(self, node, scopes):
                    terminal = True
                    continue
                value = node.children[0]; kind = self.current.result
                if isinstance(kind, OutcomeType):
                    self.result_value(value, scopes, kind)
                    terminal = True
                    continue
                self.expression(value, scopes)
                unify(value.type, Type(kind), node.token)
                self.stored.append(value); terminal = True
            elif node.kind == 'if':
                condition, yes, no = node.children
                self.expression(condition, scopes); unify(condition.type, Type('Bool'), condition.token)
                a = self.statements(yes, scopes, loop_depth)
                b = self.statements(no, scopes, loop_depth)
                terminal = a and b
            elif node.kind == 'match':
                from .owned_result_checking import match_value as match_owned_result
                matched = match_owned_result(self, node, scopes, loop_depth)
                if matched is not None:
                    terminal = matched
                    continue
                value = node.children[0]
                if value.kind == 'call' and value.value not in self.functions and value.constructor_name not in self.constructor_names:
                    fail('S_NAME', f'unknown function {value.value}', value.token)
                if not self.is_result_value(value, scopes):
                    fail('S_MATCH', 'match requires a Result local or helper call', value.token)
                result_kind = self.result_value(value, scopes, allow_owner=True)
                tags, exits = set(), []
                for arm in node.value:
                    payloads = result_kind.payloads(arm.token.text)
                    if payloads is None:
                        fail('S_MATCH', f'unknown alternative {arm.token.text} for {result_kind}', arm.token)
                    if arm.token.text in tags:
                        fail('S_MATCH', 'duplicate outcome match arm', arm.token)
                    if len(arm.value) != len(payloads):
                        fail('S_MATCH', f'{arm.token.text} requires {len(payloads)} payload bindings', arm.token)
                    tags.add(arm.token.text)
                    local = {}; arm.binding = []
                    for token, kind in zip(arm.value, payloads):
                        binding = None
                        if kind in self.resources and token.text == '_':
                            fail('S_RESOURCE', 'an acquired owner cannot be discarded', token)
                        if token.text != '_':
                            if token.text in local:
                                fail('S_DUPLICATE', 'duplicate pattern binding', token)
                            binding = Binding(token.text, token, Type(self.records[kind]) if kind in self.records else Type(kind))
                            local[token.text] = binding
                            self.current.bindings.append(binding)
                        arm.binding.append(binding)
                    exits.append(self.statements(arm.children, scopes + [local], loop_depth, reuse_scope=True))
                required = {tag for tag, _ in result_kind.variants()}
                if tags != required:
                    fail('S_MATCH', 'missing outcome arms: ' + ', '.join(sorted(required - tags)), node.token)
                terminal = all(exits)
            elif node.kind == 'while':
                condition, body = node.children
                self.expression(condition, scopes); unify(condition.type, Type('Bool'), condition.token)
                self.statements(body, scopes, loop_depth + 1)
            elif node.kind == 'for':
                from .count_iteration import check
                check(self, node, scopes, loop_depth)
            elif node.kind in ('break', 'continue'):
                if not loop_depth:
                    fail('S_CONTROL', f'{node.kind} outside a loop', node.token)
                terminal = True
        return terminal

    def check_calls(self, name, path):
        if name in path:
            fail('S_UNSUPPORTED', 'recursive calls are outside scalar-0', self.functions[name].token)
        if len(path) >= 12:
            fail('S_LIMIT', 'inline call depth exceeds 12', self.functions[name].token)
        if name not in self.call_heights:
            self.call_heights[name] = 1 + max((self.check_calls(callee, path + [name])
                for callee in sorted(self.calls[name])), default=0)
        if len(path) + self.call_heights[name] > 12:
            fail('S_LIMIT', 'inline call depth exceeds 12', self.functions[name].token)
        return self.call_heights[name]

    def constant_value(self, node):
        if node.kind in ('int', 'bool'):
            node.constant = node.value
        elif node.kind == 'neg' and node.children[0].constant is not None:
            node.constant = -node.children[0].constant
            self.check_constant_range(node)
        elif node.kind == 'not' and node.children[0].constant is not None:
            node.constant = not node.children[0].constant
        elif node.kind == 'convert':
            if node.children[0].type.root().name == 'Bool':
                fail('S_TYPE', 'Bool cannot convert to a numeric domain', node.token)
            node.constant = node.children[0].constant
            self.check_constant_range(node)
        elif node.kind == 'binary':
            a, b = (c.constant for c in node.children)
            if a is not None and b is not None:
                if node.value in ('<<', '>>'):
                    if not 0 <= b < 64:
                        fail('S_CONSTANT', 'constant shift count must be within 0..63', node.token)
                    if node.value == '<<' and a > MAX_NUMERIC >> b:
                        fail('S_CONSTANT', 'constant left shift loses unsigned word bits', node.token)
                if node.value in ('/', '%') and b == 0:
                    fail('S_CONSTANT', 'constant division/remainder requires a nonzero divisor', node.token)
                operations = {'+': lambda: a+b, '-': lambda: a-b, '*': lambda: a*b,
                              '+%': lambda: (a+b) & MAX_NUMERIC, '-%': lambda: (a-b) & MAX_NUMERIC,
                              '*%': lambda: (a*b) & MAX_NUMERIC,
                              '/': lambda: a//b, '%': lambda: a%b,
                              '&': lambda: a&b, '|': lambda: a|b, '^': lambda: a^b,
                              '<<': lambda: a<<b, '>>': lambda: a>>b,
                              '<': lambda: a<b, '<=': lambda: a<=b, '>': lambda: a>b,
                              '>=': lambda: a>=b, '==': lambda: a==b, '!=': lambda: a!=b,
                              '&&': lambda: a and b, '||': lambda: a or b}
                from .signed_numeric import signed, constant_divmod
                if node.value in ('/', '%') and signed(self, node.type.root().name):
                    quotient, remainder = constant_divmod(a, b)
                    node.constant = quotient if node.value == '/' else remainder
                else:
                    node.constant = operations[node.value]()
                self.check_constant_range(node)

    def check_constant_range(self, node):
        if node.constant is not None:
            name = node.type.root().name
            if name in self.domains:
                low, high = self.domains[name]
                if not low <= node.constant <= high:
                    fail('S_CONSTANT', f'constant is outside domain {name}', node.token)

    def source_only(self, fn):
        if isinstance(fn.result, ResultType) and fn.result in self.owned_results:
            return True
        from .entry_layout import boundary_records, eligible
        if boundary_records(fn):
            return fn.module_only or not eligible(self, fn)
        return fn.module_only or any(
            isinstance(kind, RecordType) or self.record_outcome(kind)
            for kind in (fn.result, *(kind.root().name for kind in fn.parameter_types)))

    def host_entry(self, entry):
        fn = self.functions.get(entry)
        if fn is not None and self.source_only(fn):
            fail('S_ENTRY', f'{entry} has a Source-only signature; no admitted native layout is available', fn.token)
        if fn is None or not fn.public:
            fail('S_ENTRY', 'entry must name a public function', Token(entry, 1, 1))
        return fn

    def interface_profile(self, functions):
        functions = tuple(functions)
        if any(is_mutable_byte_type(self, kind.root().name) for fn in functions for kind in fn.parameter_types):
            return 'scalar-0-mutable-bytes'
        if any(isinstance(kind.root().name, HostType) for fn in functions for kind in fn.parameter_types):
            return 'scalar-0-readonly-host'
        if any(is_word_span_type(self, kind.root().name) for fn in functions for kind in fn.parameter_types):
            return 'scalar-0-readonly-words'
        if any(is_byte_type(self, kind.root().name) for fn in functions for kind in fn.parameter_types):
            return ('scalar-0-readonly-bytes' if self.source_profile is SourceProfile.READONLY_BYTES
                    else 'scalar-0-internal-byte-views')
        return PROFILE

    def api(self, entry=None):
        functions = {n: f for n, f in self.functions.items() if f.public or f.module_only}
        resources = self.api_resource_names
        domains = self.domains
        if hasattr(self, 'api_domain_names'):
            domains = {name: bounds for name, bounds in domains.items() if name in self.api_domain_names}
        record_roots = set(getattr(self, 'api_record_names', self.public_record_names))
        sums = {name: kind for name, kind in self.sums.items()
                if not self.record_outcome(kind) or name in self.public_sum_names}
        if hasattr(self, 'api_sum_names'):
            sums = {name: kind for name, kind in sums.items() if name in self.api_sum_names}
        if entry is not None:
            if entry not in functions:
                fail('S_ENTRY', 'API selection must name a public function', Token(entry, 1, 1))
            functions = {entry: functions[entry]}
            fn = functions[entry]
            used, sums, record_roots = set(), {}, set()
            for kind in [fn.result, *(kind.root().name for kind in fn.parameter_types)]:
                if isinstance(kind, RecordType):
                    record_roots.add(kind.name)
                elif isinstance(kind, OutcomeType):
                    used.update(field for _, fields in kind.variants() for field in fields)
                    if isinstance(kind, SumType):
                        sums[kind.name] = kind
                else:
                    used.add(kind)
            domains = {name: bounds for name, bounds in domains.items() if name in used}
            resources = resources & used
        # Close the selected logical contracts, never body-only layouts. Legacy
        # scalar sum/default-domain behavior is retained when no record is used.
        for fn in functions.values():
            for kind in (fn.result, *(kind.root().name for kind in fn.parameter_types)):
                if isinstance(kind, OutcomeType):
                    record_roots.update(field for _, fields in kind.variants() for field in fields
                                        if field in self.records)
        for kind in sums.values():
            record_roots.update(field for _, fields in kind.variants() for field in fields
                                if field in self.records)
        public_records, record_domains = {}, set()
        pending_records = list(record_roots)
        while pending_records:
            name = pending_records.pop()
            if name in public_records:
                continue
            record = self.records[name]
            public_records[name] = [[field, kind] for field, kind in record.fields]
            for _, kind in record.fields:
                if kind in self.records:
                    pending_records.append(kind)
                elif kind in self.domains:
                    record_domains.add(kind)
        domains = {**domains, **{name: self.domains[name] for name in record_domains}}
        contract = {'profile': self.interface_profile(functions.values()), 'module': self.module,
                    'domains': {n: list(v) for n, v in sorted(domains.items())},
                    'functions': {n: {'parameters': [[t.text, k.root().name.api() if isinstance(k.root().name, (OutcomeType, HostType, RecordType, MutableBytesType)) else k.root().name]
                                                      for (t, _), k in zip(f.params, f.parameter_types)],
                                      'result': f.result.api() if isinstance(f.result, (OutcomeType, RecordType)) else f.result}
                                  for n, f in sorted(functions.items())}}
        for name, fn in functions.items():
            if getattr(fn, 'declared_effects', None) is not None:
                contract['functions'][name]['effects'] = list(fn.declared_effects)
        if public_records:
            contract['records'] = dict(sorted(public_records.items()))
        if resources:
            contract['resources'] = sorted(resources)
        from .entry_layout import plan as entry_plan
        native_records = {}
        for name, fn in functions.items():
            layout = entry_plan(self, fn)
            if layout is not None and not self.source_only(fn):
                contract['functions'][name]['native_words'] = layout.api()
                native_records.update({record: [list(field) for field in fields]
                                       for record, fields in layout.records})
            if self.source_only(fn):
                contract['functions'][name]['surface_only'] = True
                if fn.modes:
                    contract['functions'][name]['access'] = dict(fn.modes)
            if any(is_readonly_type(self,kind.root().name) for kind in fn.parameter_types):
                contract['functions'][name]['access']=dict(fn.modes)
        if native_records:
            contract['record_words'] = dict(sorted(native_records.items()))
        if sums:
            contract['sums'] = {name: [[tag, list(types)] for tag, types in kind.variants()]
                                for name, kind in sorted(sums.items())}
        roots = [kind.root().name.name for fn in functions.values() for kind in fn.parameter_types
                 if isinstance(kind.root().name, HostType)]
        if roots:
            from .host_schemas import build_host_schemas
            contract['hosts'] = build_host_schemas(self.library.provider.interface, roots)
        from .json_wire import encode
        contract = encode(contract)
        fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        return {**contract, 'fingerprint': fingerprint}
