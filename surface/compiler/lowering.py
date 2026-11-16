"""Lower a checked Surface program to Core source and its source map."""
import re

from .checking import is_byte_type
from .readonly_views import is_readonly_type, is_word_span_type, readonly_core_kind, is_byte_view_type, is_mutable_byte_type
from .core_calls import OutcomeCall, OwnerCall, VariantCall
from .byte_adapters import ByteAdapters
from . import owned_values, variant_values
from .model import HostCaptureType, HostType, OutcomeType, RecordType, ResultType, PROFILE, Token, fail

MAX_WORD = 2**64 - 1
EXPORT_ENTRY = 'surface_export'


def export_target(checked, requested):
    if requested is None:
        if checked.host_schemas and EXPORT_ENTRY in checked.library.names:
            raise ValueError('default export name collides with a public Core provider procedure')
        return EXPORT_ENTRY
    if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', requested):
        raise ValueError('--export-name requires one ASCII identifier')
    if checked.library and requested in checked.library.names:
        raise ValueError('--export-name collides with a public Core provider procedure')
    if requested in owned_values.worker_names(checked):
        raise ValueError('--export-name collides with an owned product worker')
    return requested


class Emitter:
    def __init__(self, checked, *, temporary_outputs=False, lazy_locals=False, byte_adapters=None):
        if not checked._ownership_validated:
            raise ValueError('incomplete typed preparation cannot be emitted')
        self.checked = checked
        self.byte_adapters = byte_adapters if byte_adapters is not None else ByteAdapters(
            checked.library.names if checked.library else ())
        self.slots, self.lines, self.maps = [], [], []
        self.slot_types, self.owner_traps = {}, {}
        if lazy_locals and not temporary_outputs:
            raise ValueError('lazy scalar locals require normalized call outputs')
        self.lazy_locals = lazy_locals
        self.temporary_outputs = temporary_outputs
        self.temporary_words = set()
        self.labels, self.expansions = 0, 0
        self.result = self.slot()
        self.trap = self.label()
        self.returns = []

    def slot_name(self, index):
        return f'v{index}'

    def slot(self, kind='word'):
        if len(self.slots) >= 256:
            fail('S_LIMIT', 'generated slot budget exceeded', Token('', 1, 1))
        name = self.slot_name(len(self.slots)); self.slots.append(name)
        self.slot_types[name] = self.checked.resource_core_names.get(kind, kind)
        return name

    def output_word(self, token, *, call_local=True):
        slot = self.slot()
        if self.temporary_outputs and call_local:
            self.temporary_words.add(slot)
        else:
            # Lazy locals have no entry initialization. An ignored payload
            # still uses ordinary storage, including on repeated calls.
            if self.lazy_locals:
                self.emit(f'set {slot} 0', token)
            self.emit(f'drop {slot}', token)
        return slot

    def persistent_word(self, slot):
        return self.slot_types[slot] == 'word' and slot not in self.temporary_words

    def call_word_exit(self, plan, actuals, edge, token, value=None, destination=None):
        # Snapshot a selected output before ending its call-local lifetime.
        # Do this before any guard can branch to a common trap continuation.
        if value in self.temporary_words:
            if destination is None:
                raise ValueError('temporary payload needs an existing destination')
            self.emit(f'set {destination} {value}', token)
            value = destination
        for name, occupancy in zip(plan.formals, plan.occupancy):
            slot = actuals[name]
            if slot in self.temporary_words:
                if occupancy[edge]:
                    self.emit(f'drop {slot}', token)
            elif not occupancy[edge] and name not in plan.owned_formals:
                self.emit(f'set {slot} 0', token)
        return value

    def label(self):
        self.labels += 1
        return f'b{self.labels}'

    def emit(self, line, token=None):
        if len(self.lines) >= 8192:
            fail('S_LIMIT', 'generated instruction budget exceeded', token or Token('', 1, 1))
        self.lines.append(line)
        self.maps.append(None if token is None else [token.line, token.column, token.source])

    def mark(self, label):
        self.emit(label + ':')

    def guard(self, value, kind, token):
        low, high = (0, 1) if kind == 'Bool' else self.checked.domains[kind]
        if low < 0:
            from .signed_numeric import guard
            guard(self, value, (low, high), token)
            return
        if low:
            self.emit(f'le {low} {value} else {self.trap}', token)
        if high < MAX_WORD:
            self.emit(f'le {value} {high} else {self.trap}', token)

    def guard_return(self, expression, value, token):
        self.guard(value, expression.type.root().name, token)

    def host_path_value(self, binding, steps, env, token, *, retained=(), final_destination=None):
        source, borrowed = env[binding], list(retained)
        for position, step in enumerate(steps):
            final = final_destination if position == len(steps) - 1 else None
            if step[0] == 'field':
                _, host, member, core = step
                destination = final if final is not None else self.slot(core)
                self.emit(f'field {destination} {source} {host}.{member}', token)
                if core != 'word':
                    borrowed.append(destination)
            elif step[0] == 'len':
                destination = self.slot()
                self.emit(f'len {destination} {source}', token)
            else:
                _, child, index = step
                outer, cleanup, ready = self.trap, self.label(), self.label()
                self.trap = cleanup
                value = str(index.value) if index.kind == 'host_position' else self.expression(index, env)
                snapshot = self.slot()
                self.emit(f'set {snapshot} {value}', index.token)
                if index.kind != 'host_position':
                    self.guard(snapshot, index.type.root().name, index.token)
                self.trap = outer
                destination = final if final is not None else self.slot(child)
                self.emit(f'get {destination} {source} {snapshot} else {cleanup}', index.token)
                self.emit(f'jump {ready}', index.token)
                self.mark(cleanup)
                for temporary in reversed(borrowed):
                    self.emit(f'clear {temporary}', index.token)
                self.emit(f'jump {outer}', index.token)
                self.mark(ready)
                borrowed.append(destination)
            source = destination
        return source, borrowed

    def expression(self, node, env):
        if node.kind == 'binary' and node.constant is not None:
            return str(int(node.constant) & MAX_WORD)
        if node.kind in ('word_load', 'word_length', 'byte_load', 'byte_length'):
            from .view_values import emit
            return emit(self, node, env)
        token = node.token
        if isinstance(node.type.root().name, RecordType):
            return self.record_value(node, env)
        if node.kind == 'host_text_compare':
            operator, descriptors = node.value
            left, retained = self.host_path_value(*descriptors[0], env, node.children[0].token)
            right, retained = self.host_path_value(*descriptors[1], env, node.children[1].token,
                                                  retained=retained)
            decision = self.slot()
            equal, different, settle = self.label(), self.label(), self.label()
            self.emit(f'str-eq {left} {right} -> {equal} {different}', token)
            self.mark(equal)
            self.emit(f'set {decision} {1 if operator == "==" else 0}', token)
            self.emit(f'jump {settle}', token)
            self.mark(different)
            self.emit(f'set {decision} {0 if operator == "==" else 1}', token)
            self.mark(settle)
            for temporary in reversed(retained):
                self.emit(f'clear {temporary}', token)
            return decision
        if node.kind in ('host_word_slice', 'host_bool_slice'):
            domain, steps = node.value if node.kind == 'host_word_slice' else (None, node.value)
            source, borrowed = self.host_path_value(node.binding, steps, env, token)
            result = source
            if domain is None:
                result = self.slot()
                self.emit(f'bool-word {result} {source}', token)
            for temporary in reversed(borrowed):
                self.emit(f'clear {temporary}', token)
            if domain is not None:
                self.guard(result, domain, token)
            return result
        if node.kind in ('host_word_path', 'host_bool_path'):
            domain, steps = node.value if node.kind == 'host_word_path' else (None, node.value)
            source, borrowed = env[node.binding], []
            for host, member, child in steps[:-1]:
                destination = self.slot(child)
                self.emit(f'field {destination} {source} {host}.{member}', token)
                borrowed.append(destination)
                source = destination
            host, member, _ = steps[-1]
            result = self.slot()
            if domain is None:
                bit = self.slot('bool')
                self.emit(f'field {bit} {source} {host}.{member}', token)
                self.emit(f'bool-word {result} {bit}', token)
                self.emit(f'clear {bit}', token)
            else:
                self.emit(f'field {result} {source} {host}.{member}', token)
            for temporary in reversed(borrowed):
                self.emit(f'clear {temporary}', token)
            if domain is not None:
                self.guard(result, domain, token)
            return result
        if node.kind == 'host_word_convert':
            domain, host, member = node.value
            result = self.slot()
            self.emit(f'field {result} {env[node.binding]} {host}.{member}', token)
            self.guard(result, domain, token)
            return result
        if node.kind == 'host_bool_field':
            host, member = node.value
            bit, result = self.slot('bool'), self.slot()
            self.emit(f'field {bit} {env[node.binding]} {host}.{member}', token)
            self.emit(f'bool-word {result} {bit}', token)
            self.emit(f'clear {bit}', token)
            return result
        if node.kind == 'field':
            values = self.record_projection(node, env)
            result = self.slot()
            self.emit(f'set {result} {values[0]}', token)
            return result
        if node.kind in ('int', 'bool', 'shift_count'):
            return str(int(node.value) & MAX_WORD)
        if node.kind == 'name':
            return env[node.binding]
        result = self.slot()
        if node.kind == 'call':
            self.call(node, env, result)
        elif node.kind == 'propagate':
            payload = self.propagated_words(node, env)
            self.emit(f'set {result} {payload[0]}', token)
        elif node.kind == 'convert':
            value = self.expression(node.children[0], env)
            self.emit(f'set {result} {value}', token)
            source_bounds = self.checked.domains.get(node.children[0].type.root().name)
            target = node.type.root().name
            low, high = self.checked.domains[target]
            if source_bounds is not None and (source_bounds[0] < 0) != (low < 0):
                from .signed_numeric import MAX
                self.emit(f'le {value} {MAX} else {self.trap}', token)
            # The operand has already run, including its entry/provider,
            # arithmetic and narrowing guards. Containment proves only this
            # final conversion; it must never bypass evaluation of the operand.
            if source_bounds is None or not (low <= source_bounds[0] and source_bounds[1] <= high):
                self.guard(result, target, token)
        elif node.kind == 'neg':
            from .signed_numeric import SIGN
            value = self.expression(node.children[0], env)
            valid = self.label()
            self.emit(f'eq {value} {SIGN} -> {self.trap} {valid}', token)
            self.mark(valid)
            self.emit(f'sub {result} 0 {value}', token)
            self.guard(result, node.type.root().name, token)
        elif node.kind == 'not':
            value = self.expression(node.children[0], env)
            self.emit(f'xor {result} {value} 1', token)
        else:
            op = node.value
            left = self.expression(node.children[0], env)
            if op in ('&&', '||'):
                right_label, done = self.label(), self.label()
                self.emit(f'set {result} {0 if op == "&&" else 1}', token)
                self.emit(f'eq {left} {1 if op == "&&" else 0} -> {right_label} {done}', token)
                self.mark(right_label)
                right = self.expression(node.children[1], env)
                self.emit(f'set {result} {right}', token); self.emit(f'jump {done}')
                self.mark(done)
            else:
                right = self.expression(node.children[1], env)
                from .signed_numeric import signed, arithmetic, product, division
                signed_operands = signed(self.checked, node.children[0].type.root().name)
                if op in ('+%', '-%', '*%'):
                    instruction = {'+%':'add', '-%':'sub', '*%':'mul'}[op]
                    self.emit(f'{instruction} {result} {left} {right}', token)
                elif signed_operands and op in ('+', '-'):
                    arithmetic(self, op, result, left, right, token)
                    self.guard(result, node.type.root().name, token)
                elif signed_operands and op == '*':
                    product(self, result, left, right, token)
                    self.guard(result, node.type.root().name, token)
                elif signed_operands and op in ('/', '%'):
                    division(self, op, result, left, right, token)
                    self.guard(result, node.type.root().name, token)
                elif op in ('<<', '>>'):
                    self.emit(f'le {right} 63 else {self.trap}', token)
                    if signed_operands:
                        if op == '<<':
                            recovered = self.slot()
                            self.emit(f'shl {result} {left} {right}', token)
                            self.emit(f'sar {recovered} {result} {right} 64', token)
                            self.emit(f'eq {recovered} {left} else {self.trap}', token)
                        else:
                            self.emit(f'sar {result} {left} {right} 64', token)
                    else:
                        if op == '<<':
                            threshold = self.slot()
                            self.emit(f'shr {threshold} {MAX_WORD} {right}', token)
                            self.emit(f'le {left} {threshold} else {self.trap}', token)
                        self.emit(f'{"shl" if op == "<<" else "shr"} {result} {left} {right}', token)
                    self.guard(result, node.type.root().name, token)
                elif op in ('&', '|', '^'):
                    self.emit(f'{ {"&":"and", "|":"or", "^":"xor"}[op]} {result} {left} {right}', token)
                    self.guard(result, node.type.root().name, token)
                elif op in ('/', '%'):
                    quotient, remainder = self.slot(), self.slot()
                    # Fresh primitive outputs stay separate from persistent
                    # scratch, including on zero refusal. clear also permits
                    # loop reentry/standalone initialization without a live drop.
                    self.temporary_words.update((quotient, remainder))
                    self.emit(f'clear {quotient}', token)
                    self.emit(f'clear {remainder}', token)
                    self.emit(f'divmod {quotient} {remainder} {left} {right} else {self.trap}', token)
                    selected = quotient if op == '/' else remainder
                    self.emit(f'set {result} {selected}', token)
                    self.emit(f'clear {quotient}', token)
                    self.emit(f'clear {remainder}', token)
                    self.guard(result, node.type.root().name, token)
                elif op in ('+', '-', '*'):
                    if op == '-':
                        self.emit(f'le {right} {left} else {self.trap}', token)
                    self.emit(f'{ {"+":"add", "-":"sub", "*":"mul"}[op]} {result} {left} {right}', token)
                    upper_left = self.checked.domains[node.children[0].type.root().name][1]
                    upper_right = self.checked.domains[node.children[1].type.root().name][1]
                    # Operation literals need not be stored domain values: their
                    # contextual type alone does not bound their actual integer.
                    if type(node.children[0].constant) is int:
                        upper_left = max(upper_left, node.children[0].constant)
                    if type(node.children[1].constant) is int:
                        upper_right = max(upper_right, node.children[1].constant)
                    if op == '+' and upper_left + upper_right > MAX_WORD:
                        self.emit(f'le {left} {result} else {self.trap}', token)
                    elif op == '*' and upper_left * upper_right > MAX_WORD:
                        high = self.slot()
                        self.emit(f'mulhi {high} {left} {right}', token)
                        self.emit(f'eq {high} 0 else {self.trap}', token)
                    self.guard(result, node.type.root().name, token)
                else:
                    inst, left, right, inverted = self.comparison(node, left, right)
                    choices = '0 1' if inverted else '1 0'
                    self.emit(f'select.{inst} {result} {left} {right} {choices}', token)
        return result

    def taken_owner(self, fn, arguments):
        """An admitted ordinary body transfers one explicit unanchored input."""
        if fn.body is None or fn.name in self.checked.operation_functions:
            return None
        for (parameter, _), kind, value in zip(fn.params, fn.parameter_types, arguments):
            if owned_values.owner_kind(self.checked, kind.root().name) is not None and fn.modes.get(parameter.text) == 'take':
                return value, kind.root().name
        return None

    def guard_call_inputs(self, fn, arguments):
        # All expression snapshots already exist; a trap here still belongs to
        # the caller. Private consuming helpers receive ownership only afterward.
        self.guard_outcome_inputs(fn, arguments)
        for (token, _), kind, value in zip(fn.params, fn.parameter_types, arguments):
            name = kind.root().name
            if isinstance(name, RecordType):
                self.guard_record(value, name, token)
            elif owned_values.owner_kind(self.checked, name) is None and not isinstance(name, OutcomeType):
                self.guard(value, name, token)

    def call(self, node, env, result):
        args = []
        for child in node.children:
            if is_byte_view_type(self.checked,child.type.root().name):
                from .byte_calls import actual
                args.append(actual(self,child,env));continue
            if is_word_span_type(self.checked, child.type.root().name):
                from .readonly_views import word_span_actual
                args.append(word_span_actual(self, child, env)); continue
            if isinstance(child.type.root().name, HostType):
                args.append(env[child.binding]); continue
            if owned_values.owner_kind(self.checked, child.type.root().name) is not None:
                args.append(env[child.binding]); continue
            if isinstance(child.type.root().name, (OutcomeType, RecordType)):
                values = self.result_value(child, env)
                snapshots = tuple(self.slot() for _ in values)
                self.copy_result(snapshots, values, child.token)
                args.append(snapshots); continue
            value = self.expression(child, env); snapshot = self.slot()
            self.emit(f'set {snapshot} {value}', child.token); args.append(snapshot)
        fn = self.checked.functions[node.value]
        if fn.body is None:
            reborrowed = any(is_byte_type(self.checked, child.type.root().name) and
                             child.binding is not None and
                             is_mutable_byte_type(self.checked, child.binding.type.root().name)
                             for child in node.children)
            self.library_call(fn, args, result, node.token,
                              windowed=any(child.kind == 'byte_window' for child in node.children),
                              reborrowed=reborrowed)
        else:
            taken = self.taken_owner(fn, args)
            wrapper = taken is not None and (owned_values.product(self.checked, taken[1]) is not None or
                       isinstance(taken[1], ResultType) and taken[1] in getattr(self.checked, 'owned_results', {}))
            if wrapper:
                # Argument guards precede the consuming entry. Once entered,
                # traps settle this callee's wrapper and bypass its old cleanup.
                self.guard_call_inputs(fn, args)
                outer = self.owner_traps[taken[0]][1]
                owned_values.install_cleanup(self, *taken, outer, node.token)
            self.function(fn, args, result)
            if wrapper:
                self.trap = outer

    def call_outputs(self, plan, actuals, token, *, ignored=()):
        for name, occupancy in zip(plan.formals, plan.occupancy):
            if not occupancy[0] and name not in actuals:
                actuals[name] = self.output_word(token, call_local=name not in ignored)

    def payload_types(self, fields):
        leaves = []
        for field in fields:
            record = self.checked.records.get(field)
            leaves.extend(record.leaf_types if record is not None else (field,))
        return tuple(leaves)

    def guard_payload(self, values, fields, token):
        leaves = self.payload_types(fields)
        for value, field in zip(values, leaves):
            self.guard(value, field, token)
        for value in values[len(leaves):]:
            self.emit(f'eq {value} 0 else {self.trap}', token)

    def library_call(self, fn, args, result, token, *, windowed=False, reborrowed=False):
        plan = self.checked.externals[fn.name]
        if isinstance(plan, VariantCall):
            labels = {tag: self.label() for tag, _ in plan.alternatives}
            done = self.label()
            self.variant_call(fn, plan, args, result[1:], labels, token)
            for tag_id, (tag, kinds) in enumerate(plan.alternatives):
                self.mark(labels[tag])
                for slot, kind in zip(result[1:], kinds):
                    self.guard(slot, kind, token)
                self.emit(f'set {result[0]} {tag_id}', token)
                for slot in result[1 + len(kinds):]:
                    self.emit(f'set {slot} 0', token)
                self.emit(f'jump {done}', token)
            self.mark(done)
            return
        if isinstance(plan, OutcomeCall):
            return self.outcome_library_call(fn, plan, args, result, token, windowed=windowed, reborrowed=reborrowed)
        actuals = dict(zip(plan.inputs, args))
        for value, kind in zip(args, fn.parameter_types):
            if kind.root().name not in self.checked.resources:
                self.guard(value, kind.root().name, token)
        self.call_outputs(plan, actuals, token)
        good, bad, done = self.label(), self.label(), self.label()
        self.emit(f'call {plan.procedure} {" ".join(actuals[name] for name in plan.formals)} -> {good} {bad}', token)
        if isinstance(plan, OwnerCall) and plan.mode == 'take':
            # Consumption precedes returned-payload guards on either exit.
            self.trap = self.owner_traps[actuals[plan.owner]][1]
        for tag, label, field, kind in ((0, good, plan.success, fn.result.ok),
                                       (1, bad, plan.error, fn.result.err)):
            self.mark(label)
            value = actuals[field] if field is not None else str(plan.constants[tag])
            value = self.call_word_exit(plan, actuals, tag + 1, token, value, result[1])
            self.guard(value, kind, token)
            self.copy_result(result, (str(tag), value), token)
            self.emit(f'jump {done}', token)
        self.mark(done)

    def variant_call(self, fn, plan, args, payload, labels, token):
        actuals = dict(zip(plan.inputs, args))
        for value, kind in zip(args, fn.parameter_types):
            self.guard(value, kind.root().name, token)
        inputs = ' '.join(actuals[n] for n in plan.formals if n != plan.result)
        arms = [' '.join((tag, *payload[:len(kinds)], '->', labels[tag])) for tag, kinds in plan.alternatives]
        self.emit(f'match call {plan.procedure} {inputs} else {self.trap} with ' + ' | '.join(arms), token)

    def outcome_library_call(self, fn, plan, args, result, token, *, windowed=False, reborrowed=False):
        actuals = dict(zip(plan.inputs, args))
        for value, kind in zip(args, fn.parameter_types):
            if not is_readonly_type(self.checked,kind.root().name):
                self.guard(value, kind.root().name, token)
        # Metadata cannot authorize the mutable backing: the adapter's bytes
        # formal is required even for a bare loan or an outcome with no Err word.
        from .readonly_views import SpanWindow
        if reborrowed or any(isinstance(arg, SpanWindow) for arg in args) or (windowed and plan.readonly_inputs and plan.error):
            return self.window_outcome_call(fn, plan, args, result, token)
        self.call_outputs(plan, actuals, token)
        good, bad, done = self.label(), self.label(), self.label()
        self.emit(f'call {plan.procedure} {" ".join(actuals[name] for name in plan.formals)} -> {good} {bad}', token)
        tags = [name for name, _ in fn.result.variants()]
        for name, label, edge, fields in (('Ok', good, 1, plan.success), ('Err', bad, 2, plan.error)):
            self.mark(label)
            # Every selected output must survive before any call-local word is
            # restored or dropped, including the separate temporary-word emitter.
            for destination, field in zip(result[1:], fields):
                self.emit(f'set {destination} {actuals[field]}', token)
            self.call_word_exit(plan, actuals, edge, token)
            self.emit(f'set {result[0]} {tags.index(name)}', token)
            for destination, kind in zip(result[1:], fn.result.payloads(name)):
                self.guard(destination, kind, token)
            for destination in result[1+len(fields):]:
                self.emit(f'set {destination} 0', token)
            self.emit(f'jump {done}', token)
        self.mark(done)

    def window_outcome_call(self, fn, plan, args, result, token):
        tags = [name for name, _ in fn.result.variants()]
        from .readonly_views import SpanWindow
        windows = [(field, arg) for field, arg in zip(plan.inputs, args) if isinstance(arg, SpanWindow)]
        span_window = windows[0][0] if windows else None
        helper = self.byte_adapters.bind(plan, tags, token, span_window=span_window)
        args = [arg.parent if isinstance(arg, SpanWindow) else arg for arg in args]
        if windows:
            _, window = windows[0]
            args.extend((window.first, window.count))
        # Live in/out carriers survive a before-entry refusal without inventing
        # a provider payload. Argument snapshots were taken before these writes.
        for destination in result:
            self.emit(f'set {destination} 0', token)
        selected, done = self.label(), self.label()
        self.emit(f'call {helper} {" ".join([*args, *result])} -> {selected} {self.trap}', token)
        self.mark(selected)
        self.guard(result[0], 'Bool', token)
        for index, (name, fields) in enumerate(fn.result.variants()):
            active, next_case = self.label(), self.label()
            self.emit(f'eq {result[0]} {index} -> {active} {next_case}', token)
            self.mark(active)
            self.guard_payload(result[1:], fields, token)
            self.emit(f'jump {done}', token)
            self.mark(next_case)
        self.emit(f'jump {self.trap}', token)
        self.mark(done)

    def owner_match(self, node, env, result, returned, loop):
        call = node.children[0]
        fn = self.checked.functions[call.value]; plan = self.checked.externals[fn.name]
        ok_arm = next(a for a in node.value if a.token.text == 'Ok')
        err_arm = next(a for a in node.value if a.token.text == 'Err')
        # Keep a discarded payload in its existing word through the domain guard.
        ignored = plan.error if err_arm.binding[0] is None else None
        owner = env[ok_arm.binding[0]]
        actuals = {plan.owner: owner}
        for name, child in zip(plan.inputs, call.children):
            value = self.expression(child, env); snapshot = self.slot()
            self.emit(f'set {snapshot} {value}', child.token)
            self.guard(snapshot, child.type.root().name, child.token)
            actuals[name] = snapshot
        self.call_outputs(plan, actuals, node.token, ignored=(ignored,))
        labels = {'Ok': self.label(), 'Err': self.label()}
        outer, cleanup, done = self.trap, self.label(), self.label()
        self.owner_traps[owner] = (cleanup, outer)
        self.emit(f'call {plan.procedure} {" ".join(actuals[n] for n in plan.formals)} -> {labels["Ok"]} {labels["Err"]}', node.token)
        falls, after = False, outer
        for arm in node.value:
            good = arm.token.text == 'Ok'; tag = 0 if good else 1
            self.mark(labels[arm.token.text]); self.trap = cleanup if good else outer
            value = (actuals[plan.error] if plan.error else str(plan.constants[1])) if not good else None
            destination = env[arm.binding[0]] if not good and arm.binding[0] is not None else None
            value = self.call_word_exit(plan, actuals, tag + 1, node.token, value, destination)
            if not good:
                self.guard(value, fn.result.err, arm.token)
                if arm.binding[0] is not None:
                    self.emit(f'set {env[arm.binding[0]]} {value}', arm.token)
            if self.statements(arm.children, env, result, returned, loop):
                after = self.trap
                self.emit(f'jump {done}'); falls = True
        self.owner_cleanup(owner, plan.nominal, cleanup, outer, node.token)
        # Generating the cleanup block must not restore an owner consumed on
        # every continuing arm. Terminal arms do not determine this join.
        self.trap = after
        if falls: self.mark(done)
        return falls

    def owner_cleanup(self, owner, nominal, cleanup, outer, token):
        product = owned_values.product(self.checked, nominal)
        if product is not None:
            owned_values.cleanup(self, owner, product, cleanup, outer, token)
            return
        if isinstance(nominal, ResultType) and nominal in getattr(self.checked, 'owned_results', {}):
            from .owned_result_values import cleanup as cleanup_result
            cleanup_result(self, owner, self.checked.owned_results[nominal], cleanup, outer, token)
            return
        # Modeled traps discard ordinary cleanup payloads without another guard.
        self.mark(cleanup); self.trap = outer
        finalizer = self.checked.resources[nominal].text
        finish = self.checked.externals[finalizer]
        args = {finish.owner: owner}
        self.call_outputs(finish, args, token)
        yes, no = self.label(), self.label()
        self.emit(f'call {finish.procedure} {" ".join(args[n] for n in finish.formals)} -> {yes} {no}', token)
        for index, label in ((1, yes), (2, no)):
            self.mark(label)
            self.call_word_exit(finish, args, index, token)
            self.emit(f'jump {outer}', token)

    def transition_match(self, node, env, result, returned, loop):
        call = node.children[0]
        fn = self.checked.functions[call.value]; plan = self.checked.externals[fn.name]
        actuals = {}
        for name, child in zip(plan.inputs, call.children):
            if name == plan.owner:
                actuals[name] = env[child.binding]
            else:
                value = self.expression(child, env); snapshot = self.slot()
                self.emit(f'set {snapshot} {value}', child.token)
                self.guard(snapshot, child.type.root().name, child.token)
                actuals[name] = snapshot
        input_cleanup, outer = self.owner_traps[actuals[plan.owner]]
        bindings = {arm.token.text: next(b for b in arm.binding if b is not None and
                    b.type.root().name in self.checked.resources) for arm in node.value}
        owner = env[bindings['Ok']]
        actuals[plan.output_owner] = owner
        ignored = {plan.success if arm.token.text == 'Ok' else plan.error
                   for arm in node.value if None in arm.binding}
        self.call_outputs(plan, actuals, node.token, ignored=ignored)
        labels = {'Ok': self.label(), 'Err': self.label()}
        cleanup, done = self.label(), self.label()
        self.owner_traps[owner] = (cleanup, outer)
        self.emit(f'call {plan.procedure} {" ".join(actuals[n] for n in plan.formals)} -> {labels["Ok"]} {labels["Err"]}', node.token)
        falls, after = False, outer
        for arm in node.value:
            tag = 0 if arm.token.text == 'Ok' else 1
            self.mark(labels[arm.token.text])
            # The old source binding has ended. Core may have returned a new
            # slot or retained the input; protect the selected owner before guards.
            retained = tag == 1 and plan.retained_error
            self.trap = input_cleanup if retained else cleanup
            selected_owner = actuals[plan.owner] if retained else owner
            branch_env = {**env, bindings[arm.token.text]: selected_owner}
            field = plan.success if tag == 0 else plan.error
            value = actuals[field] if field is not None else str(plan.constants[tag])
            destination = next((branch_env[binding] for binding, kind in
                zip(arm.binding, fn.result.payloads(arm.token.text))
                if binding is not None and kind not in self.checked.resources), None)
            value = self.call_word_exit(plan, actuals, tag + 1, node.token, value, destination)
            for binding, kind in zip(arm.binding, fn.result.payloads(arm.token.text)):
                if kind in self.checked.resources:
                    continue
                self.guard(value, kind, arm.token)
                if binding is not None:
                    self.emit(f'set {branch_env[binding]} {value}', arm.token)
            if self.statements(arm.children, branch_env, result, returned, loop):
                after = self.trap
                self.emit(f'jump {done}'); falls = True
        self.owner_cleanup(owner, plan.output_nominal, cleanup, outer, node.token)
        self.trap = after
        if falls: self.mark(done)
        return falls

    def import_prefix(self):
        imports = [f'import {self.checked.library.import_path}', ''] if self.checked.externals or self.checked.host_schemas else []
        return imports + owned_values.definitions(self.checked)

    def record_value(self, node, env, outputs=None):
        if node.kind == 'name':
            return env[node.binding]
        record = node.type.root().name
        outputs = outputs or tuple(self.slot() for _ in range(record.width))
        if node.kind == 'field':
            self.copy_result(outputs, self.record_projection(node, env), node.token)
        elif node.kind == 'propagate':
            self.copy_result(outputs, self.propagated_words(node, env), node.token)
        elif node.kind == 'record':
            snapshots = []
            # Complete and guard each argument before evaluating its successor;
            # publish no replacement field until every snapshot is ready.
            for child, (_, kind) in zip(node.children, record.fields):
                value = self.expression(child, env)
                if kind in self.checked.records:
                    saved = tuple(self.slot() for _ in value)
                    self.copy_result(saved, value, child.token)
                    self.guard_record(saved, self.checked.records[kind], child.token)
                    snapshots.extend(saved)
                else:
                    saved = self.slot()
                    self.emit(f'set {saved} {value}', child.token)
                    self.guard(saved, kind, child.token)
                    snapshots.append(saved)
            self.copy_result(outputs, snapshots, node.token)
        else:
            self.call(node, env, outputs)
        return outputs

    def record_projection(self, node, env):
        parent = node.children[0].type.root().name
        values = self.record_value(node.children[0], env)
        offset = 0
        for name, kind in parent.fields:
            width = self.checked.records[kind].width if kind in self.checked.records else 1
            if name == node.value:
                return values[offset:offset + width]
            offset += width
        raise ValueError('checked record projection is missing its declared field')

    def guard_record(self, values, record, token):
        for value, kind in zip(values, record.leaf_types):
            self.guard(value, kind, token)

    def propagated_words(self, node, env):
        kind = node.children[0].type.root().name
        values = self.result_value(node.children[0], env)
        success, failure = self.label(), self.label()
        self.emit(f'eq {values[0]} 0 -> {success} {failure}', node.token)
        self.mark(failure)
        outputs, returned = self.returns[-1]
        error_width = self.checked.records[kind.err].width if kind.err in self.checked.records else 1
        # Copy only the exact active fault, then pad the destination carrier.
        self.copy_result(outputs, ('1', *values[1:1 + error_width],
                                   *('0' for _ in outputs[1 + error_width:])), node.token)
        self.emit(f'jump {returned}', node.token)
        self.mark(success)
        width = self.checked.records[kind.ok].width if kind.ok in self.checked.records else 1
        return values[1:1 + width]

    def result_value(self, node, env, outputs=None):
        if isinstance(node.type.root().name, RecordType):
            return self.record_value(node, env, outputs)
        if node.kind == 'name':
            value = env[node.binding]
            if isinstance(value, variant_values.Stored):
                return variant_values.words(self, value, node.type.root().name, node.token, outputs)
            return value
        kind = node.type.root().name
        outputs = outputs or tuple(self.slot() for _ in range(kind.width))
        if node.kind == 'result':
            values = []
            for child in node.children:
                value = self.expression(child, env)
                child_type = child.type.root().name
                if isinstance(child_type, RecordType):
                    self.guard_record(value, child_type, child.token)
                    values.extend(value)
                else:
                    self.guard(value, child_type, child.token)
                    values.append(value)
            tag = [name for name, _ in kind.variants()].index(node.value)
            self.emit(f'set {outputs[0]} {tag}', node.token)
            for output, value in zip(outputs[1:], values + ['0'] * (kind.width - 1 - len(values))):
                self.emit(f'set {output} {value}', node.token)
        else:
            self.call(node, env, outputs)
        return outputs

    def copy_result(self, outputs, values, token):
        for output, value in zip(outputs, values):
            self.emit(f'set {output} {value}', token)

    def match_edges(self, expression, env, token):
        """Branch to each constructor and describe its active payload words."""
        values = self.result_value(expression, env)
        variants = expression.type.root().name.variants()
        labels = {name: self.label() for name, _ in variants}
        done = self.label()
        if len(variants) == 1:
            self.emit(f'jump {labels[variants[0][0]]}', token)
        for index, (name, _) in enumerate(variants[:-1]):
            last = index == len(variants) - 2
            following = labels[variants[-1][0]] if last else self.label()
            self.emit(f'eq {values[0]} {index} -> {labels[name]} {following}', token)
            if not last:
                self.mark(following)
        return labels, done, {name: values[1:] for name, _ in variants}

    def comparison(self, node, left, right):
        from .signed_numeric import bias, signed
        op = node.value
        if op not in ('==','!=') and signed(self.checked, node.children[0].type.root().name):
            left, right = bias(self, left, node.token), bias(self, right, node.token)
        if op in ('>','>='):
            left, right = right, left
        inst = {'==':'eq','!=':'eq','<':'lt','>':'lt','<=':'le','>=':'le'}[op]
        return inst, left, right, op == '!='

    def condition(self, node, env, yes, no):
        if node.kind == 'binary' and node.value in ('&&','||'):
            second = self.label()
            self.condition(node.children[0], env, second if node.value=='&&' else yes,
                           no if node.value=='&&' else second)
            self.mark(second)
            self.condition(node.children[1], env, yes, no)
            return
        if node.kind == 'not':
            self.condition(node.children[0], env, no, yes)
            return
        if node.kind == 'binary' and node.value in ('==', '!=', '<', '<=', '>', '>='):
            # Keep operand evaluation and every check on the ordinary value
            # path. Only the intermediate Boolean and its join disappear.
            left = self.expression(node.children[0], env)
            right = self.expression(node.children[1], env)
            instruction, left, right, inverted = self.comparison(node, left, right)
            if inverted:
                yes, no = no, yes
            self.emit(f'{instruction} {left} {right} -> {yes} {no}', node.token)
        else:
            value = self.expression(node, env)
            self.emit(f'eq {value} 1 -> {yes} {no}', node.token)

    def statements(self, statements, env, result, returned, loop=None):
        for node in statements:
            token = node.token
            if node.kind == 'byte_store':
                from .view_values import emit_store
                emit_store(self, node, env)
            elif node.kind == 'scalar_task':
                from .scalar_task_values import emit as emit_task
                if not emit_task(self, node, env, result, returned, loop):
                    return False
            elif node.kind == 'owned_unpack':
                owned_values.unpack(self, node, env)
            elif node.kind == 'bind' and node.children[0].kind == 'owned_result_propagate':
                from .owned_result_values import propagated_binding
                propagated_binding(self, node, env)
            elif node.kind == 'bind' and node.children[0].kind == 'owned_construct':
                owned_values.construct(self, node, env)
            elif (node.kind == 'bind' and isinstance(node.binding.type.root().name, ResultType) and
                  node.binding.type.root().name in getattr(self.checked, 'owned_results', {})):
                from .owned_result_values import bind_call as bind_owned_result
                bind_owned_result(self, node, env)
            elif node.kind == 'bind' and owned_values.product(self.checked, node.binding.type.root().name) is not None:
                owned_values.bind_call(self, node, env)
            elif node.kind == 'owned_result_return':
                from .owned_result_values import returned as return_owned_result
                return_owned_result(self, node, env, result, returned)
                return False
            elif node.kind == 'owned_result_match':
                from .owned_result_values import match as match_owned_result
                if not match_owned_result(self, node, env, result, returned, loop):
                    return False
            elif node.kind == 'owned_return_call':
                # Result is a distinct, typed vacant output, never a word temp.
                self.call(node.children[0], env, result)
                self.emit(f'jump {returned}', token)
                return False
            elif node.kind == 'owned_return':
                owned_values.returned(self, node, env, result, returned)
                return False
            elif node.kind == 'field_assign':
                from .record_updates import emit
                emit(self, node, env)
            elif node.kind == 'record_bind':
                value = node.children[0]
                record = value.type.root().name
                values = self.record_value(value, env)
                offset = 0
                for binding, (_, kind) in zip(node.binding, record.fields):
                    nested = self.checked.records.get(kind)
                    width = nested.width if nested is not None else 1
                    if binding is not None:
                        if nested is not None:
                            self.copy_result(env[binding], values[offset:offset + width], binding.token)
                        else:
                            self.emit(f'set {env[binding]} {values[offset]}', binding.token)
                    offset += width
            elif node.kind in ('bind', 'assign'):
                if isinstance(env[node.binding], variant_values.Stored):
                    variant_values.bind(self, env[node.binding], node.children[0], env)
                    continue
                if isinstance(node.binding.type.root().name, (OutcomeType, RecordType)):
                    outputs = env[node.binding]
                    values = self.result_value(node.children[0], env, outputs)
                    if values != outputs:
                        self.copy_result(outputs, values, token)
                    continue
                value = self.expression(node.children[0], env)
                self.guard(value, node.binding.type.root().name, token)
                self.emit(f'set {env[node.binding]} {value}', token)
            elif node.kind == 'refuse':
                self.emit(f'jump {self.trap}', token)
                return False
            elif node.kind == 'return':
                if isinstance(result, tuple):
                    # Calls and constructors write directly into output slots.
                    values = self.result_value(node.children[0], env, result)
                    if values != result:
                        self.copy_result(result, values, token)
                    self.emit(f'jump {returned}', token)
                    return False
                value = self.expression(node.children[0], env)
                self.guard_return(node.children[0], value, token)
                self.emit(f'set {result} {value}', token)
                self.emit(f'jump {returned}', token)
                return False
            elif node.kind == 'if':
                condition, yes_body, no_body = node.children
                yes, no, done = self.label(), self.label(), self.label()
                self.condition(condition, env, yes, no)
                before = self.trap
                self.mark(yes); a = self.statements(yes_body, env, result, returned, loop)
                after_yes = self.trap
                if a: self.emit(f'jump {done}')
                self.trap = before
                self.mark(no); b = self.statements(no_body, env, result, returned, loop)
                if b: self.emit(f'jump {done}')
                if a: self.trap = after_yes
                if a or b: self.mark(done)
                else: return False
            elif node.kind == 'owner_match':
                if not self.owner_match(node, env, result, returned, loop):
                    return False
            elif node.kind == 'transition_match':
                if not self.transition_match(node, env, result, returned, loop):
                    return False
            elif node.kind == 'match':
                falls = variant_values.match(self, node, env, result, returned, loop)
                if falls is not None:
                    if not falls:
                        return False
                    continue
                labels, done, payloads = self.match_edges(node.children[0], env, token)
                falls_through = False
                before, after = self.trap, self.trap
                for arm in node.value:
                    self.trap = before
                    self.mark(labels[arm.token.text])
                    offset = 0
                    values = payloads[arm.token.text]
                    for binding, field in zip(arm.binding, node.children[0].type.root().name.payloads(arm.token.text)):
                        record = self.checked.records.get(field)
                        width = record.width if record is not None else 1
                        if binding is not None:
                            if record is not None:
                                self.copy_result(env[binding], values[offset:offset + width], binding.token)
                            else:
                                self.emit(f'set {env[binding]} {values[offset]}', binding.token)
                        offset += width
                    if self.statements(arm.children, env, result, returned, loop):
                        after = self.trap
                        self.emit(f'jump {done}')
                        falls_through = True
                self.trap = after
                if falls_through: self.mark(done)
                else: return False
            elif node.kind == 'while':
                before = self.trap
                header, body, done = self.label(), self.label(), self.label()
                self.emit(f'jump {header}'); self.mark(header)
                self.condition(node.children[0], env, body, done)
                self.mark(body)
                if self.statements(node.children[1], env, result, returned, (done, header)):
                    self.emit(f'jump {header}')
                # A returning body may consume its owner. The zero-iteration
                # path still has entry custody and must retain its cleanup.
                self.trap = before
                self.mark(done)
            elif node.kind == 'for':
                # A fresh snapshot is required even when the endpoint is just
                # a local: assignments in the body cannot change the trip count.
                before = self.trap
                value = self.expression(node.children[0], env)
                bound = self.slot()
                self.emit(f'set {bound} {value}', token)
                kind = node.binding.type.root().name
                self.guard(bound, kind, token)
                index = env[node.binding]
                self.emit(f'set {index} 0', node.value)
                header, body, latch, done = (self.label() for _ in range(4))
                self.emit(f'jump {header}'); self.mark(header)
                self.emit(f'lt {index} {bound} -> {body} {done}', token)
                self.mark(body)
                if self.statements(node.children[1], env, result, returned, (done, latch)):
                    self.emit(f'jump {latch}')
                # Continue always visits this latch; break and return bypass it.
                # The internal word literal is not a Source value of the index
                # domain (in particular, the singleton domain 0..0 is valid).
                self.trap = before
                self.mark(latch)
                # A reached header gives index < bound <= domain maximum.
                # The index Binding is immutable, the captured bound is fresh
                # and unexposed, and scalar calls operate on isolated copies.
                # This unit step cannot wrap or leave the domain; every other
                # entry, endpoint, expression and payload guard stays in place.
                self.emit(f'add {index} {index} 1', token)
                self.emit(f'jump {header}')
                self.mark(done)
            elif node.kind in ('break', 'continue'):
                self.emit(f'jump {loop[0 if node.kind == "break" else 1]}', token)
                return False
        return True

    def function(self, fn, args, result, *, checked_inputs=False):
        self.expansions += 1
        if self.expansions > 128:
            fail('S_LIMIT', 'call expansion budget exceeded', fn.token)
        parameters = dict(zip(fn.bindings, args))
        env = {binding: variant_values.Stored(self.slot(plan.storage),plan) if (plan := self.checked.variant_bindings.get(binding))
               else parameters[binding] if binding in parameters and (owned_values.owner_kind(self.checked, binding.type.root().name) is not None or is_readonly_type(self.checked,binding.type.root().name))
               else self.slot(product.core_name) if (product := owned_values.product(self.checked, binding.type.root().name)) is not None
               else self.slot(self.checked.owned_results[binding.type.root().name].core_name) if (isinstance(binding.type.root().name, ResultType) and binding.type.root().name in self.checked.owned_results)
               else tuple(self.slot() for _ in range(binding.type.root().name.width)) if isinstance(binding.type.root().name, (OutcomeType, RecordType))
               else self.slot(binding.type.root().name.core) if isinstance(binding.type.root().name, HostCaptureType)
               else self.slot(binding.type.root().name if binding.type.root().name in self.checked.resources else 'word') for binding in fn.bindings}
        for binding, value in zip(fn.bindings, args):
            if owned_values.owner_kind(self.checked, binding.type.root().name) is not None or is_readonly_type(self.checked,binding.type.root().name):
                continue
            elif isinstance(binding.type.root().name, (OutcomeType, RecordType)):
                self.copy_result(env[binding], value, binding.token)
                if not checked_inputs and isinstance(binding.type.root().name, RecordType):
                    self.guard_record(env[binding], binding.type.root().name, binding.token)
            else:
                self.emit(f'set {env[binding]} {value}', binding.token)
                if not checked_inputs:
                    self.guard(env[binding], binding.type.root().name, binding.token)
        captures, outer = [], self.trap
        for node in fn.body:
            if node.kind != 'host_capture':
                break
            root, steps = node.value
            selected, prefix = self.host_path_value(root, steps, env, node.token,
                                                   final_destination=env[node.binding])
            # Only initializer temporaries settle here. Earlier persistent
            # captures belong to the prior failure chain; selected is now live.
            for temporary in reversed(prefix):
                if temporary != selected:
                    self.emit(f'clear {temporary}', node.token)
            captures.append(selected)
            previous, cleanup, ready = self.trap, self.label(), self.label()
            self.emit(f'jump {ready}', node.token)
            self.mark(cleanup)
            self.emit(f'clear {selected}', node.token)
            self.emit(f'jump {previous}', node.token)
            self.mark(ready)
            self.trap = cleanup
        body = fn.body[len(captures):]
        returned = self.label()
        # Inline normal return settles this callee only; its caller retains
        # separate live captures and supplies the prior failure continuation.
        self.returns.append((result, returned))
        self.statements(body, env, result, returned)
        self.returns.pop()
        self.mark(returned)
        if captures:
            for capture in reversed(captures):
                self.emit(f'clear {capture}', fn.token)
            self.trap = outer

    def guard_outcome_inputs(self, fn, arguments):
        """Validate the complete canonical word contract at an exported boundary."""
        for (token, _), inferred, values in zip(fn.params, fn.parameter_types, arguments):
            kind = inferred.root().name
            if isinstance(kind, ResultType) and kind in getattr(self.checked, 'owned_results', {}):
                continue
            if not isinstance(kind, OutcomeType):
                continue
            variants = kind.variants()
            self.emit(f'le {values[0]} {len(variants)-1} else {self.trap}', token)
            if len(values) == 1:
                continue
            done = self.label()
            for index, (_, fields) in enumerate(variants):
                if index + 1 < len(variants):
                    selected, next_case = self.label(), self.label()
                    self.emit(f'eq {values[0]} {index} -> {selected} {next_case}', token)
                    self.mark(selected)
                self.guard_payload(values[1:], fields, token)
                self.emit(f'jump {done}', token)
                if index + 1 < len(variants):
                    self.mark(next_case)
            self.mark(done)

    def program(self, entry, args):
        if self.checked.host_schemas:
            fail('S_VIEW', 'host roots require a checked callable export', Token('', 1, 1))
        if self.checked.externals:
            fail('S_UNSUPPORTED', 'Core library calls require emit-core-export', Token('', 1, 1))
        fn = self.checked.host_entry(entry)
        from .entry_layout import boundary_records
        if boundary_records(fn):
            fail('S_UNSUPPORTED', 'record boundaries require emit-core-export; standalone execution is scalar-only', fn.token)
        if any(is_readonly_type(self.checked,kind.root().name) for kind in fn.parameter_types):
            fail('S_VIEW','byte roots require a checked typed export',fn.token)
        if isinstance(fn.result, OutcomeType) or any(isinstance(kind.root().name, OutcomeType) for kind in fn.parameter_types):
            fail('S_UNSUPPORTED', 'outcome boundaries require emit-core-export; standalone execution is scalar-only', fn.token)
        if len(args) != len(fn.params):
            fail('S_INPUT', f'entry needs {len(fn.params)} input values', fn.token)
        values = []
        for arg, (_, kind) in zip(args, fn.params):
            if kind.text == 'Bool':
                if type(arg) is not bool:
                    fail('S_INPUT', 'Bool input requires JSON true or false', fn.token)
            else:
                from .signed_numeric import MIN, MAX
                signed_input = self.checked.domains[kind.text][0] < 0
                low, high = (MIN, MAX) if signed_input else (0, MAX_WORD)
                if type(arg) is not int or not low <= arg <= high:
                    fail('S_INPUT', 'input is outside its numeric word carrier', fn.token)
            values.append(str(int(arg) & MAX_WORD))
        from .scalar_task_values import TaskWorkers
        self.task_workers = TaskWorkers(self.checked, {'main'},
            temporary_outputs=self.temporary_outputs, lazy_locals=self.lazy_locals)
        self.function(fn, values, self.result)
        for slot in self.slots:
            if slot != self.result:
                self.emit(f'clear {slot}')
        self.emit('return ok'); self.mark(self.trap); self.emit('cleanup'); self.emit('return err')
        prefix = [f'# Generated by Vive Surface {PROFILE}; no resource operations.',
                  f'proc main in {self.result}?:word ok = {self.result} err =']
        scratch = [slot for slot in self.slots if slot != self.result]
        if scratch:
            prefix.append('  locals ' + ' '.join(f'{slot}:{self.slot_types[slot]}' for slot in scratch))
        prefix += [f'  set {slot} 0' for slot in self.slots]
        body = [line if line.endswith(':') else '  ' + line for line in self.lines]
        source = '\n'.join(prefix + body + ['end', ''])
        mapping = [{'core_line': len(prefix)+i+1, 'line': pos[0], 'column': pos[1],
                    **({'source': pos[2]} if pos[2] is not None else {})}
                   for i, pos in enumerate(self.maps) if pos is not None]
        if self.task_workers.parts:
            lines = source.splitlines()
            self.task_workers.append(lines, mapping)
            source = '\n'.join(lines) + '\n'
        return source, mapping

    def program_export(self, entry, *, export_name=None):
        fn = self.checked.host_entry(entry)
        from .entry_layout import plan as entry_plan
        layout = entry_plan(self.checked, fn)
        # A Source helper's view needs a real Core window frame. Substituting
        # the actual operand into its inline body would lose that scope.
        window_callers = getattr(self.checked, 'window_callers', ())
        pending, seen = ([entry] if window_callers else []), set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in window_callers:
                from .shared import emit_shared
                return emit_shared(self.checked, entry, export_name=export_name,
                                   temporary_outputs=self.temporary_outputs,
                                   lazy_locals=self.lazy_locals)
            pending.extend(self.checked.calls.get(name, ()))
        target = export_target(self.checked, export_name)
        self.byte_adapters.reserved.add(target)
        from .scalar_task_values import TaskWorkers
        self.task_workers = TaskWorkers(self.checked, self.byte_adapters.reserved,
            temporary_outputs=self.temporary_outputs, lazy_locals=self.lazy_locals)
        result_width = layout.result_words if layout is not None else fn.result.width if isinstance(fn.result, OutcomeType) else 1
        outputs = (self.result, *(self.slot() for _ in range(result_width - 1)))
        arguments = [tuple(self.slot() for _ in range(layout.parameters[index][2] if layout is not None else kind.root().name.width))
                     if isinstance(kind.root().name, (OutcomeType, RecordType)) else self.slot(readonly_core_kind(self.checked,kind.root().name) or 'word')
                     for index, kind in enumerate(fn.parameter_types)]
        values = [slot for argument in arguments for slot in (argument if isinstance(argument, tuple) else (argument,))]
        if layout is not None and (tuple(values) != layout.input_formals or tuple(outputs) != layout.output_formals):
            raise ValueError('record entry allocation differs from its canonical word layout')
        self.guard_outcome_inputs(fn, arguments)
        self.function(fn, arguments, outputs if isinstance(fn.result, (OutcomeType, RecordType)) else self.result)
        scratch = [slot for slot in self.slots if slot not in (*values, *outputs)]
        for slot in scratch:
            if not self.lazy_locals and self.persistent_word(slot):
                self.emit(f'drop {slot}')
        self.emit('return ok')
        self.mark(self.trap)
        for slot in scratch:
            if not self.lazy_locals and self.persistent_word(slot):
                self.emit(f'drop {slot}')
        for slot in outputs:
            self.emit(f'drop {slot}')
        self.emit('return err')
        host_slots = {slot for slot, kind in zip(arguments, fn.parameter_types)
                      if isinstance(kind.root().name, HostType)}
        inputs = ' '.join([*[f'val {slot}:{self.slot_types[slot]}' if self.slot_types[slot] == 'word' or slot in host_slots
                             else f'{slot}:{self.slot_types[slot]}' for slot in values],
                           *[f'{slot}?:word' for slot in outputs]])
        success = ' '.join(outputs)
        prefix = [*self.import_prefix(),
                  f'# Generated by Vive Surface {PROFILE}; direct scalar export.',
                  f'proc {target} in {inputs} ok = {success} err =']
        if scratch:
            prefix.append('  locals ' + ' '.join(f'{slot}:{self.slot_types[slot]}' for slot in scratch))
        prefix += [f'  set {slot} 0' for slot in self.slots if slot not in values and self.persistent_word(slot)
                   and (not self.lazy_locals or slot in outputs)]
        body = [line if line.endswith(':') else '  ' + line for line in self.lines]
        lines = prefix + body + ['end', '']
        mapping = [{'core_line': len(prefix)+i+1, 'line': pos[0], 'column': pos[1],
                    **({'source': pos[2]} if pos[2] is not None else {})}
                   for i, pos in enumerate(self.maps) if pos is not None]
        self.task_workers.append(lines, mapping)
        self.byte_adapters.append(lines, mapping)
        return '\n'.join(lines), mapping
