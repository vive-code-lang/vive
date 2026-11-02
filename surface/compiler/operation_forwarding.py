"""Standalone private source forwarding of complete checked Core operations."""
from .model import MAX_DOMAIN, Token, fail
from .checking import Checked
from .operation_calls import project
from .operation_literals import emit_private, specialize


def selects_provider(module):
    # Explicit Surface imports keep precedence, including an alias named core.
    return 'core' not in module.imports and any(
        fn.forwarding is not None and fn.forwarding.target.text.startswith('core.')
        for fn in module.functions.values())


class OperationForwardings(Checked):
    def __init__(self, module, library):
        token = next(fn.token for fn in module.functions.values() if fn.forwarding is not None)
        if library is None:
            fail('S_LIBRARY', 'private Core forwarding requires a checked --core-library provider', token)
        if module.imports or module.domains or module.parser.sums or module.parser.resources:
            fail('S_OPERATION', 'private operation forwarding requires a standalone module without local types', token)
        self.source, self.module = module.text, module.name
        self.library, self.functions = library, module.functions
        self.domains, self.sums, self.resources, self.externals = {}, {}, {}, {}
        self.api_resource_names = set()
        self.calls = {name: set() for name in self.functions}
        self.operation_literal_units = {}
        work = 0
        for name, fn in self.functions.items():
            declaration = fn.forwarding
            if fn.public or declaration is None or name == 'core':
                fail('S_OPERATION', 'operation units contain only private provider forwarding declarations', fn.token)
            parts = declaration.target.text.split('.')
            if len(parts) != 2 or parts[0] != 'core':
                fail('S_OPERATION', 'select one public operation in the checked core provider', declaration.target)
            if 'surface_'+name == 'surface_export' or 'surface_'+name in library.names:
                fail('S_OPERATION', 'private unit name collides with a reserved/provider procedure', fn.token)
            values = {}
            for formal, value in declaration.bindings:
                if value.kind != 'int':
                    fail('S_OPERATION', 'operation bindings require unsigned integer literals', value.token)
                if not 0 <= value.value <= MAX_DOMAIN:
                    fail('S_UNSUPPORTED', 'operation literal exceeds the existing Surface numeric bound', value.token)
                values[formal.text] = value.value
            try:
                operation = project(library, parts[1])
                words = {field.name for field in operation.formals if field.core_type == 'word'}
                if set(values) != words:
                    raise ValueError('bind every scalar role and no resource role before private entry')
                plan = specialize(operation, values)
            except ValueError as error:
                fail('S_OPERATION', str(error), declaration.target)
            work += len(emit_private(plan, name).splitlines())
            if work > 8192:
                fail('S_LIMIT', 'operation forwarding exceeds the generated instruction budget', fn.token)
            self.operation_literal_units[name] = plan
        self.operation_unit_names = tuple(self.operation_literal_units)

    def operation_contract(self, name):
        plan = self.operation_literal_units[name]
        return dict(public=False, source_target='core.'+plan.operation.procedure,
            bound_literals=dict(plan.literals),
            roles=[dict(name=f.name, core_type=f.core_type, anchor=f.anchor,
                        entry=f.entry, ok=f.ok, err=f.err) for f in plan.boundary.formals],
            ordinary_exits={edge: list(plan.boundary.roles(edge)) for edge in ('ok', 'err')},
            transport='private flat Core exits; no scalar Result tag, stored product or host grant',
            cleanup='no synthesized trap, cancellation, wait or finalizer')


def emit_unit(checked, entry):
    plan = checked.operation_literal_units.get(entry)
    if plan is None:
        fail('S_OPERATION', 'select a private operation forwarding declaration', Token(entry, 1, 1))
    prefix = 'import '+checked.library.import_path+'\n\n'
    body = emit_private(plan, entry)
    token = checked.functions[entry].token
    mappings = [dict(core_line=index+1+prefix.count('\n'), line=token.line, column=token.column,
                     **({'source': token.source} if token.source is not None else {}))
                for index, line in enumerate(body.splitlines()) if line]
    return prefix+body, mappings
