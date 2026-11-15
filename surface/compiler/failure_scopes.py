"""Bounded failure-scope expansion, admitted through the module loader.

Markers first become ordinary acquisition matches. A private typed phase and
the existing custody walk identify failure edges by actual Binding identity.
Expansion returns to untyped ordinary nodes; the normal Checked constructor
then rechecks the entire program with no planning callback before it can escape.
"""
from .core_calls import OwnerCall
from dataclasses import replace

from .model import Node, ResultType, fail
from .parser import Parser
from .checking import Checked
from .ownership import check_ownership
from .profiles import SourceProfile


def walk(value):
    from .pattern_bindings import nodes
    yield from nodes(value)


class _Parser(Parser):
    def __init__(self, source, **options):
        super().__init__(source, **options)
        # The actual parse descriptor, never inferred from a convenient Token.
        self._scope_parse_source = source
        self._scope_parse_name = options.get('source_name')

    def parse(self):
        result = super().parse()
        self._scope_parse_identity = (self._scope_parse_source, self._scope_parse_name, result[2])
        return result

    def statement(self):
        if self.token.text != 'using':
            return super().statement()
        origin = self.take('using')
        policy = self.take()
        if policy.text not in ('keep', 'replace'):
            fail('S_SCOPE', 'failure scope requires an explicit keep or replace policy', policy)
        name = self.name()
        self.take(':=')
        acquisition = self.expression()
        self.take(';')
        if acquisition.kind != 'call':
            fail('S_SCOPE', 'failure scope requires a direct owner acquisition without postfix propagation', acquisition.token)
        return Node('failure_scope', origin, value=(policy, name), children=[acquisition])


class _Parsed:
    def __init__(self, parser, module, domains, functions):
        self.__dict__.update(parser.__dict__)
        self.result = (module, domains, functions)

    def parse(self):
        return self.result


def _counted_marker_stack(functions, resources):
    """Recognize the bounded all-marked count composition before expansion.

    Ordinary count preflight and both complete typed checks still apply. This
    selects no inferred ownership, provider effect or cached admission fact.
    """
    acquiring = {name for name, fn in functions.items()
                 if isinstance(fn.result, ResultType) and
                 isinstance(fn.result.ok, str) and fn.result.ok in resources}
    marked, candidate = set(), False
    for fn in functions.values():
        syntax = list(walk(fn.body))
        markers = [node for node in syntax if node.kind == 'failure_scope']
        marked.update(id(node.children[0]) for node in markers)
        if (len(markers) >= 2 and
                any(node.kind == 'for' for node in syntax)):
            candidate = True
    return candidate and all(
        id(node) in marked for fn in functions.values() for node in walk(fn.body)
        if node.kind == 'call' and node.value in acquiring)


class _MixedPatterns:
    """Expansion-local syntax identities; never authority for final custody."""
    def __init__(self, functions, root_functions):
        self.records, self.violations, self.used = {}, [], set()
        self.functions = set()
        for name, fn in functions.items():
            patterns = [n for n in walk(fn.body) if n.kind == 'pattern_bind']
            markers = [n for n in walk(fn.body) if n.kind == 'failure_scope']
            if not patterns or not markers:
                continue
            self.functions.add(name)
            if root_functions is not None and name not in root_functions:
                self.violations.append((patterns[0].token, 'imported mixed functions require a separate profile'))
            if len(patterns) > 1:
                self.violations.append((patterns[1].token, 'mixed functions admit one scalar pattern'))
            if len(markers) != 1:
                self.violations.append((markers[1].token, 'mixed functions admit one using marker'))
            direct = {id(n): i for i, n in enumerate(fn.body)}
            for pattern in patterns:
                prefix = []
                if id(pattern) not in direct or id(markers[0]) not in direct:
                    self.violations.append((pattern.token, 'mixed patterns require the immediate function block'))
                elif direct[id(pattern)] < direct[id(markers[0])]:
                    self.violations.append((pattern.token, 'mixed patterns must follow their using marker'))
                else:
                    prefix = fn.body[direct[id(markers[0])]+1:direct[id(pattern)]]
                self.records[id(pattern)] = (name, pattern, pattern.token.text, prefix)
            if any(n.kind in ('while', 'for') for n in walk(fn.body)):
                self.violations.append((patterns[0].token, 'mixed patterns do not yet admit loops'))

    def validate(self, checked):
        # Ordinary pattern/type/custody checks run first. These restrictions
        # describe this admission slice, not a replacement ownership checker.
        if self.violations:
            token, message = self.violations[0]
            fail('S_SCOPE', message, token)
        targeted = {name for name, fn in checked.functions.items() if fn.core_target is not None}
        for _ in checked.functions:
            targeted |= {name for name, callees in checked.calls.items() if callees & targeted}
        for name, pattern, tag, prefix in self.records.values():
            reached = [n for n in walk(checked.functions[name].body) if n is pattern]
            if (len(reached) != 1 or pattern.kind != 'match' or len(pattern.children) != 1
                    or len(pattern.value) != 2):
                fail('S_SCOPE', 'mixed pattern continuation lost its checked syntax identity', pattern.token)
            selected = [arm for arm in pattern.value if arm.token.text == tag]
            if len(selected) != 1 or selected[0].children:
                fail('S_SCOPE', 'mixed pattern continuation lost its checked syntax identity', pattern.token)
            kind = pattern.children[0].type.root().name
            if not isinstance(kind, ResultType) or checked.record_outcome(kind):
                fail('S_SCOPE', 'mixed patterns currently require scalar Result outcomes', pattern.token)
            for node in walk(checked.functions[name].body):
                if node.kind == 'call' and node.value in targeted:
                    fail('S_SCOPE', 'mixed patterns do not yet admit explicit Core targets or instances', node.token)
            for node in walk(prefix):
                if node.kind == 'call':
                    plan = checked.externals.get(node.value)
                    if isinstance(plan, OwnerCall) and plan.mode in ('take', 'transition'):
                        fail('S_SCOPE', 'mixed pattern prefix cannot explicitly consume an owner', node.token)
            for node in walk(pattern.children[0]):
                if node.kind == 'call':
                    plan = checked.externals.get(node.value)
                    if isinstance(plan, OwnerCall) and plan.mode in ('take', 'transition'):
                        fail('S_SCOPE', 'mixed pattern RHS requires a retained owner call', node.token)

    def finish(self):
        if self.used != self.records.keys():
            record = next(record for key, record in self.records.items() if key not in self.used)
            fail('S_SCOPE', 'mixed pattern continuation was not rebuilt exactly once', record[1].token)


class _Expand:
    def __init__(self, tokens, patterns, origins=None):
        self.names = {token.text for token in tokens}
        self.next_name = 0
        self.count = 0
        self.marked = {}
        self.failures = {}
        self.renamed = {}
        self.patterns = patterns
        self.origins = origins
        self.origin = None
        self.owner_origins = {} if origins is not None and origins.available else None

    def fresh(self, token):
        while True:
            name = '__vive_scope_' + str(self.next_name)
            self.next_name += 1
            if name not in self.names:
                self.names.add(name)
                return replace(token, text=name)

    def charge(self, token):
        self.count += 1
        if self.count > 8192:
            fail('S_LIMIT', 'failure-scope expansion exceeds 8192 syntax nodes', token)

    def node(self, kind, token, value=None, children=None, *, lineage=None, role=None, part=None):
        self.charge(token)
        node = Node(kind, token, value=value, children=[] if children is None else children)
        if self.origins is not None and self.origins.available:
            if lineage is None:
                if role is not None and self.origin is not None:
                    lineage = self.origin.synthetic(role, part=part)
            if lineage is not None:
                lineage.copy_to(node)
        return node

    def name(self, token, role, part):
        return self.node('name', token, value=token.text, role=role, part=part)

    def returned_error(self, token, value, role):
        error = self.node('call', replace(token, text='Err'), value='Err', children=[value], role=role, part='result')
        return self.node('return', token, children=[error], role=role, part='return')

    def markers(self, nodes):
        """An acquisition's remaining lexical block becomes its Ok arm."""
        output = []
        for node in reversed(nodes):
            self.origin = getattr(node, '_scope_origin', None)
            if node.kind == 'failure_scope':
                policy, name = node.value
                error = self.fresh(node.token)
                good = self.node('arm', replace(node.token, text='Ok'), value=[name], children=output, role='acquire-ok', part='Ok')
                bad = self.node('arm', replace(node.token, text='Err'), value=[error],
                                children=[self.returned_error(node.token, self.name(error, 'acquire-refusal', 'payload'), 'acquire-refusal')], role='acquire-err', part='Err')
                match = self.node('match', node.token, value=[bad, good], children=node.children,
                                  lineage=replace(self.origin, declarations=()) if self.origin is not None else None)
                if self.origin is not None:
                    self.origin.synthetic('acquire-ok', declarations=self.origin.declarations, part='Ok').copy_to(good)
                match.failure_policy = policy.text
                output = [match]
            else:
                if node.kind == 'if':
                    node.children[1:] = [self.markers(branch) for branch in node.children[1:]]
                elif node.kind == 'match':
                    for arm in node.value:
                        arm.children = self.markers(arm.children)
                output.insert(0, node)
        return output

    def collect(self, checked):
        for fn in checked.functions.values():
            marked = [n for n in walk(fn.body) if hasattr(n, 'failure_policy')]
            if not marked:
                continue
            if not isinstance(fn.result, ResultType):
                fail('S_SCOPE', 'failure scopes require a scalar Result return contract', fn.token)
            if any(kind.root().name in checked.resources for kind in fn.parameter_types):
                fail('S_SCOPE', 'failure scopes with incoming owners require a separate profile', fn.token)
            for match in marked:
                value = match.children[0]
                plan = checked.externals.get(value.value)
                if (not isinstance(plan, OwnerCall) or plan.mode != 'acquire'):
                    fail('S_SCOPE', 'failure scope requires an owner-free acquisition refusal', match.token)
                good = next(arm for arm in match.value if arm.token.text == 'Ok')
                owner = good.binding[0]
                if self.owner_origins is not None:
                    lineage = getattr(good, '_scope_origin', None)
                    if lineage is not None and len(lineage.declarations) == 1:
                        self.owner_origins[owner] = lineage.declarations[0]
                nominal = owner.type.root().name
                terminal = checked.resources[nominal]
                if terminal is None:
                    fail('S_SCOPE', 'pending duties cannot use synchronous failure cleanup', match.token)
                finalizer = checked.functions[terminal.text]
                if finalizer.result.err != fn.result.err:
                    fail('S_SCOPE', 'finalizer and enclosing error contracts must match exactly', match.token)
                self.marked[owner] = (match.failure_policy, terminal)
                self.renamed[owner] = self.fresh(owner.token)

    def failure_site(self, fn, node, live, expected):
        if expected or not live or any(owner not in self.marked for owner in live):
            return False
        if node.kind == 'return':
            value = node.children[0]
            if value.kind != 'result' or value.value != 'Err':
                return False
        self.failures[id(node)] = (tuple(live), fn.result.err)
        return True

    def clean(self, node):
        lineage = getattr(node, '_scope_origin', None)
        kind = {'owner_match': 'match', 'transition_match': 'match',
                'convert': 'call', 'result': 'call', 'record': 'call'}.get(node.kind, node.kind)
        token, value = node.token, node.value
        if node.kind == 'name' and node.binding in self.renamed:
            token = self.renamed[node.binding]
            # Keep each use's source span, not the acquisition's span.
            token = replace(node.token, text=token.text)
            value = token.text
        if node.kind == 'arm':
            value = [replace(t, text=self.renamed[b].text) if b in self.renamed else t
                     for t, b in zip(node.value, node.binding)]
        if node.kind == 'arm':
            children = self.statements(node.children)
        else:
            children = [self.clean(child) if isinstance(child, Node) else self.statements(child)
                        for child in node.children]
        if kind == 'match':
            value = [self.clean(arm) for arm in node.value]
        self.origin = lineage
        cleaned = self.node(kind, token, value=value, children=children, lineage=lineage)
        cleaned.constructor = node.constructor
        return cleaned

    def cleanup(self, live, carry, token):
        output = []
        for owner in reversed(live):
            policy, terminal = self.marked[owner]
            caught = self.fresh(token)
            owner_key = self.owner_origins.get(owner) if self.owner_origins is not None else None
            def part(label):
                return (owner_key, label) if self.owner_origins is not None else None
            call = self.node('call', replace(token, text=terminal.text), value=terminal.text,
                             children=[self.name(replace(token, text=self.renamed[owner].text), 'cleanup', part('owner'))], role='cleanup', part=part('call'))
            good = self.node('arm', replace(token, text='Ok'), value=[replace(token, text='_')], role='cleanup', part=part('Ok'))
            replacement = ([self.node('assign', replace(token, text=carry.text), children=[self.name(caught, 'cleanup', part('caught'))], role='cleanup', part=part('replace'))]
                           if policy == 'replace' else [])
            bad = self.node('arm', replace(token, text='Err'), value=[caught], children=replacement, role='cleanup', part=part('Err'))
            output.append(self.node('match', token, value=[good, bad], children=[call], role='cleanup', part=part('match')))
        output.append(self.returned_error(token, self.name(carry, 'cleanup', 'carry'), 'cleanup'))
        return output

    def statements(self, nodes):
        output, pending, index = [], [], 0
        while True:
            while index < len(nodes):
                node = nodes[index]
                self.origin = getattr(node, '_scope_origin', None)
                if id(node) in self.patterns.records:
                    if id(node) in self.patterns.used:
                        fail('S_SCOPE', 'mixed pattern continuation was rebuilt twice', node.token)
                    self.patterns.used.add(id(node))
                    _, original, tag, _ = self.patterns.records[id(node)]
                    if node is not original or node.kind != 'match':
                        fail('S_SCOPE', 'mixed pattern continuation changed identity', node.token)
                    arms = []
                    for arm_index, arm in enumerate(node.value):
                        cleaned = self.clean(arm)
                        if arm.token.text == tag:
                            # As before, clean/charge this empty arm before its
                            # lexical suffix, and remaining arms after that suffix.
                            pending.append(('pattern', output, node, arms, arm_index + 1, cleaned))
                            output, index = [], index + 1
                            break
                        arms.append(cleaned)
                    else:
                        # Normal mixed validation guarantees a selected arm. Keep
                        # the old no-selected-arm behavior for internal callers.
                        cleaned = self.node('match', node.token, value=arms,
                                            children=[self.clean(node.children[0])],
                                            lineage=getattr(node, '_scope_origin', None))
                        cleaned.constructor = node.constructor
                        if hasattr(node, '_scope_origin'):
                            node._scope_origin.copy_to(cleaned)
                        output.append(cleaned)
                        index = len(nodes)
                    continue
                value = node.children[0] if node.kind in ('bind', 'assign', 'field_assign', 'return') else None
                if value is not None and value.kind == 'propagate' and id(value) in self.failures:
                    live, _ = self.failures[id(value)]
                    caught = self.fresh(node.token)
                    result = node.token if node.kind == 'bind' else self.fresh(node.token)
                    pending.append(('propagate', output, node, live, caught, result))
                    # Work on this same list from the next index. Each suffix has
                    # one consumer; do not copy nodes[index + 1:] at every prefix.
                    output, index = [], index + 1
                    continue
                if node.kind == 'return' and id(node) in self.failures:
                    live, error_type = self.failures[id(node)]
                    carry = self.fresh(node.token)
                    lineage = getattr(node, '_scope_origin', None)
                    expression = self.clean(value.children[0])
                    self.origin = lineage
                    carry_lineage = (replace(lineage.synthetic('primary-error', part='carry'), entry=lineage.entry)
                                     if lineage is not None else None)
                    output.append(self.node('bind', carry, value=error_type,
                                            children=[expression], lineage=carry_lineage))
                    output.extend(self.cleanup(live, carry, node.token))
                else:
                    output.append(self.clean(node))
                index += 1
            if not pending:
                return output
            kind, prefix, node, first, second, third = pending.pop()
            self.origin = getattr(node, '_scope_origin', None)
            if kind == 'propagate':
                live, caught, result = first, second, third
                continuation = output
                if node.kind == 'assign':
                    continuation.insert(0, self.node('assign', node.token,
                                                    children=[self.name(result, 'propagation', 'value')], role='propagation', part='assign'))
                elif node.kind == 'field_assign':
                    # Retain the root and field, not the fresh payload name as
                    # an assignment target. Final checking rebuilds its layout.
                    continuation.insert(0, self.node('field_assign', node.token, value=node.value,
                                                    children=[self.name(result, 'propagation', 'value')], role='propagation', part='field-assign'))
                lineage = getattr(node, '_scope_origin', None)
                good_lineage = (lineage.synthetic('propagation', declarations=lineage.declarations, part='Ok')
                                if lineage is not None and node.kind == 'bind' else None)
                good = self.node('arm', replace(node.token, text='Ok'), value=[result],
                                 children=continuation, role='propagation', lineage=good_lineage, part='Ok')
                bad = self.node('arm', replace(node.token, text='Err'), value=[caught],
                                children=self.cleanup(live, caught, node.token), role='propagation', part='Err')
                cleaned = self.node('match', node.token, value=[bad, good],
                                    children=[self.clean(node.children[0].children[0])],
                                    lineage=replace(lineage, declarations=()) if lineage is not None else None)
            else:
                arms, arm_index, selected = first, second, third
                selected.children = output
                arms.append(selected)
                for remaining in range(arm_index, len(node.value)):
                    arms.append(self.clean(node.value[remaining]))
                cleaned = self.node('match', node.token, value=arms,
                                    children=[self.clean(node.children[0])],
                                            lineage=getattr(node, '_scope_origin', None))
                cleaned.constructor = node.constructor
            prefix.append(cleaned)
            output = prefix
            # The suspended invocation returned immediately after rebuilding its
            # suffix. Resume its parent, rather than traversing the tail again.
            nodes, index = (), 0


def probe(source, library=None, *, source_name=None, experimental_loops=False, terminal_sharing=False,
          source_profile=SourceProfile.CONTROL, trace_authored_origins=False):
    """Return a fully rechecked ordinary program; the caller enforces module admission."""
    if type(trace_authored_origins) is not bool:
        raise ValueError('trace_authored_origins requires an actual bool')
    parser = _Parser(source, source_name=source_name,
        experimental_byte_views=source_profile is SourceProfile.READONLY_BYTES)
    if terminal_sharing and not experimental_loops:
        fail('S_SCOPE', 'terminal sharing requires the standalone internal loop probe', parser.token)
    module, domains, functions = parser.parse()
    if experimental_loops and not parser.public.isdisjoint(parser.resources):
        name = next(name for name in parser.resources if name in parser.public)
        fail('S_SCOPE', 'loop failure scopes require private resources', parser.declaration_tokens[name])
    return check_parsed(source, library, _Parsed(parser, module, domains, functions),
                        tokens=parser.tokens, experimental_loops=experimental_loops,
                        terminal_sharing=terminal_sharing, source_profile=source_profile,
                        trace_authored_origins=trace_authored_origins)


def check_parsed(source, library, parsed, *, tokens, experimental_loops=False, terminal_sharing=False,
                 source_profile=SourceProfile.CONTROL, root_functions=None, trace_authored_origins=False):
    """Expand already linked declarations, then repeat ordinary typing/custody."""
    if type(trace_authored_origins) is not bool:
        raise ValueError('trace_authored_origins requires an actual bool')
    if terminal_sharing and not experimental_loops:
        fail('S_SCOPE', 'terminal sharing requires the standalone internal loop probe', tokens[0])
    module, domains, functions = parsed.parse()
    has_scope = any(n.kind == 'failure_scope' for f in functions.values() for n in walk(f.body))
    if source_profile is SourceProfile.READONLY_BYTES:
        # Direct internal probes must preserve the same raw count/profile
        # boundary as Graph.check before markers become ordinary matches.
        from .count_iteration import parsed_group, preflight
        preflight([parsed_group(functions, domains, parsed)], source_profile)
    origins = None
    if trace_authored_origins:
        from .scope_origins import Builder
        origins = Builder(source, parsed, functions)
    from .pattern_bindings import raw_clone
    if not has_scope:
        result = Checked(source, library, parsed=parsed, source_profile=source_profile)
        if origins is not None:
            result._scope_origin_ledger = origins.finish(result)
        return result

    # Preserve the original restriction unless the complete graph selects the
    # new all-marked count composition. Rechecking must retain this restriction
    # even after expansion removes marker syntax.
    marker_stack = (source_profile is SourceProfile.READONLY_BYTES and
                    _counted_marker_stack(functions, parsed.resources))
    if any(n.kind == 'for' for f in functions.values() for n in walk(f.body)):
        parsed._count_single_owner = not marker_stack

    # Private preparation turns a pattern into ordinary matches, but its
    # selected payload belongs to the enclosing block. Cleaning that match and
    # rechecking it would lose the payload's continuing-predecessor scope.
    # Keep raw syntax only for these unmarked helpers, after module linking has
    # already qualified their calls and contextual constructors.
    pattern_helpers = [name for name, fn in functions.items()
                       if any(n.kind == 'pattern_bind' for n in walk(fn.body))]
    mixed = _MixedPatterns(functions, root_functions)
    snapshot_nodes = 0
    for name in pattern_helpers:
        for node in walk(functions[name].body):
            snapshot_nodes += 1
            if snapshot_nodes > 8192:
                fail('S_LIMIT', 'failure-scope pattern snapshots exceed 8192 syntax nodes', node.token)
    # The cumulative preflight completes before allocating any syntax clone.
    raw_patterns = {name: raw_clone(functions[name].body) for name in pattern_helpers
                    if name not in mixed.functions}

    expanded = _Expand(tokens, mixed, origins)
    skeletons = {}
    for name, fn in functions.items():
        markers = [n for n in walk(fn.body) if n.kind == 'failure_scope']
        if markers:
            if not isinstance(fn.result, ResultType):
                fail('S_SCOPE', 'failure scopes require an enclosing Result contract', markers[0].token)
            policies = {n.value[0].text for n in markers}
            if len(policies) != 1:
                fail('S_SCOPE', 'mixed failure policies require a separate profile', markers[0].token)
            if experimental_loops and any(n.kind in ('while', 'for') for n in walk(fn.body)):
                limit = 4 if marker_stack and any(n.kind == 'for' for n in walk(fn.body)) else 1
                if len(markers) > limit:
                    message = ('loop failure experiment admits one marked acquisition per function'
                               if limit == 1 else
                               'count failure profile admits at most 4 marked acquisitions per function')
                    fail('S_SCOPE', message, markers[limit if limit > 1 else 0].token)
            roots = {id(n.children[0]) for n in walk(fn.body)
                     if n.kind in ('bind', 'assign', 'field_assign') and n.children[0].kind == 'propagate'}
            for node in walk(fn.body):
                if node.kind in ('while', 'for'):
                    if not experimental_loops and name not in mixed.functions:
                        fail('S_SCOPE', 'loops are outside the failure-scope experiment', node.token)
                    inner = next((n for n in walk(node.children[1]) if n.kind == 'failure_scope'), None)
                    if inner is not None:
                        fail('S_SCOPE', 'marked acquisition inside a loop requires a separate profile',
                             inner.token if source_profile is SourceProfile.READONLY_BYTES else node.token)
                if node.kind == 'propagate' and id(node) not in roots:
                    fail('S_SCOPE', 'failure-scope propagation requires a complete statement operand', node.token)
        skeletons[name] = replace(fn, body=None, bindings=[], parameter_types=[])
        if hasattr(fn, '_scope_function'):
            skeletons[name]._scope_function = fn._scope_function
            skeletons[name]._scope_parameters = fn._scope_parameters
        if fn.body is not None:
            fn.body = expanded.markers(fn.body)
            remaining = next((n for n in walk(fn.body) if n.kind == 'failure_scope'), None)
            if remaining is not None:
                fail('S_SCOPE', 'failure scope marker was not expanded', remaining.token)
    # This private value never escapes: complete ordinary validation follows.
    prepared = object.__new__(Checked)
    prepared._prepare(source, library, parsed=parsed, source_profile=source_profile)
    expanded.collect(prepared)
    check_ownership(prepared, failure_site=expanded.failure_site,
                    single_owner_functions=mixed.functions)
    mixed.validate(prepared)
    if terminal_sharing:
        from .terminal_tails import share
        terminal_report=share(prepared,expanded.marked,tokens)
    expanded.count = 0
    rewritten = {}
    for name, fn in prepared.functions.items():
        if name in raw_patterns:
            # Charge exactly the privately normalized Nodes that clean would
            # rebuild; the raw snapshot's smaller size must not evade the
            # shared final expansion budget. Typed Bindings/Types stay private.
            for node in walk(fn.body):
                expanded.charge(node.token)
            body = raw_patterns[name]
        else:
            body = expanded.statements(fn.body) if fn.body is not None else None
        rewritten[name] = replace(skeletons[name], body=body)
        if hasattr(skeletons[name], '_scope_function'):
            rewritten[name]._scope_function = skeletons[name]._scope_function
            rewritten[name]._scope_parameters = skeletons[name]._scope_parameters
    mixed.finish()
    result = Checked(source, library, parsed=_Parsed(parsed, module, domains, rewritten),
                     source_profile=source_profile, single_owner_functions=mixed.functions)
    result.failure_scope_report = dict(experimental=True, public_admission=False,
        marked_owners=len(expanded.marked), failure_sites=len(expanded.failures),
        expanded_syntax_nodes=expanded.count, ordinary_custody_rechecked=True)
    if origins is not None:
        result._scope_origin_ledger = origins.finish(result)
    if experimental_loops:
        result.failure_scope_report['loop_scope'] = True
    if terminal_sharing:
        result.failure_scope_report['terminal_sharing'] = terminal_report
    return result
